import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup48

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d21015 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 61 ∨ ¬ v 6 ∨ ¬ v 102 ∨ v 20 ∨ v 612 ∨ ¬ v 10 ∨ v 21 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b458 : v 458 := u4x1 (d18769 v h) b457 b20 (neg2 b378)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  exact u4x4 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b52) (neg2 b53)

theorem d21016 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b8 : ¬ v 8 := u9x0 (d21015 v h) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b3 : ¬ v 3 := u12x0 (d21013 v h) b17 (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  exact u10x10 (d21014 v h) b8 b3 b17 (neg2 b6) b20 b576 b444 b2 b60 (neg2 b18)

theorem d21017 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 8 ∨ ¬ v 6 ∨ ¬ v 102 ∨ v 217 ∨ v 20 ∨ ¬ v 29 ∨ ¬ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b5 : v 5 := u9x3 (d19763 v h) (neg2 b87) b339 (neg2 b58) b443 b27 (neg2 b101) b444 b291
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  exact u7x7 (d18035 v h) b24 b319 b367 b32 b20 (neg2 b102) (neg2 b93)

theorem d21018 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 101 ∨ v 27 ∨ v 576 ∨ v 608 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b23 : ¬ v 23 := u4x1 h.g4.c348 (neg2 b18) (neg2 b34) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c432 (neg2 b26) (neg2 b34) (neg2 b39)
  exact u10x10 (d18055 v h) b23 b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443

theorem d21020 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 5 ∨ ¬ v 94 ∨ ¬ v 86 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 10 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  exact u8x8 (d20873 v h) b15 b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)

theorem d21021 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ v 8 ∨ ¬ v 6 ∨ ¬ v 102 ∨ v 217 ∨ v 20 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : ¬ v 173 := u13x0 (d21017 v h) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b29) (neg2 b10) b444 (neg2 b58) b443
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b94 : v 94 := u6x0 (d19530 v h) b8 (neg2 b3) b20 b87 (neg2 b17)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b5 : v 5 := u8x0 (d20900 v h) (neg2 b94) b27 b19 (neg2 b101) b444 (neg2 b58) b443
  have b16 : ¬ v 16 := u11x0 (d21020 v h) (neg2 b5) (neg2 b94) (neg2 b86) (neg2 b3) (neg2 b17) (neg2 b6) (neg2 b102) (neg2 b508) (neg2 b10) (neg2 b58)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u9x9 (d18733 v h) b23 b364 b580 (neg2 b94) (neg2 b86) b361 b313 b316 b579

theorem d21022 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 35 ∨ ¬ v 34 ∨ v 19 ∨ v 30 ∨ v 3 ∨ v 8 ∨ v 27 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ v 608 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b79 : ¬ v 79 := u13x1 (d20830 v h) b19 b27 b608 b340 b292 b607 b30 (neg2 b101) b444 b291 b339 b443
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b88 : ¬ v 88 := u13x4 (d20856 v h) b35 b79 (neg2 b34) b30 b27 (neg2 b173) b194 (neg2 b101) b608 b20 (neg2 b58) (neg2 b18)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : v 24 := u12x1 (d19831 v h) b35 b339 (neg2 b101) b27 b444 b21 b257 b20 b291 b443 (neg2 b93)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b26 : ¬ v 26 := u15x1 (d20914 v h) b4 (neg2 b16) (neg2 b93) (neg2 b85) b3 b144 (neg2 b102) b572 b544 b20 b59 b2 b60 (neg2 b18)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  exact u5x5 (d18841 v h) b26 b78 b154 b152 b153

theorem d21023 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 34 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b8 : ¬ v 8 := u9x0 (d21015 v h) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b17 : v 17 := u11x0 (d21016 v h) (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b3 : ¬ v 3 := u12x0 (d21021 v h) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b173 : ¬ v 173 := u17x0 (d21022 v h) b35 (neg2 b34) b19 b30 b3 b8 b27 (neg2 b102) (neg2 b85) b20 b608 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b11 : v 11 := u13x1 (d20097 v h) b2 (neg2 b85) (neg2 b172) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b5 : ¬ v 5 := u14x11 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b94 : ¬ v 94 := u10x5 (d18749 v h) b35 (neg2 b102) b443 b289 b19 b444 b337 b27 (neg2 b86)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12) (neg2 b16)

theorem d21024 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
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
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b8 : ¬ v 8 := u9x0 (d21015 v h) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b17 : v 17 := u11x0 (d21016 v h) (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b3 : ¬ v 3 := u12x0 (d21021 v h) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : v 35 := u13x0 (d21023 v h) (neg2 b34) b19 (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d21025 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 16 ∨ v 144 ∨ v 154 ∨ ¬ v 93 ∨ v 152 ∨ v 78 ∨ v 3 ∨ v 544 ∨ v 572 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ v 59 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b26 : ¬ v 26 := u15x1 (d20914 v h) b4 (neg2 b16) (neg2 b93) (neg2 b85) b3 b144 (neg2 b102) b572 b544 b20 b59 b2 b60 (neg2 b18)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  exact u5x5 (d18841 v h) b26 b78 b154 b152 b153

theorem d21026 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 35 ∨ v 19 ∨ v 152 ∨ v 3 ∨ v 8 ∨ v 27 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b4 : v 4 := u17x0 (d21025 v h) (neg2 b16) b144 b154 (neg2 b93) b152 b78 b3 b544 b572 (neg2 b102) (neg2 b85) b20 b59 b2 b60 (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  exact u12x12 (d19831 v h) b35 b24 b339 (neg2 b101) b27 b444 b21 b257 b20 b291 b443 (neg2 b93)

theorem d21027 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 19 ∨ v 152 ∨ v 3 ∨ v 8 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ v 548 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : ¬ v 173 := u15x0 (d21026 v h) b35 b19 b152 b3 b8 b27 (neg2 b102) (neg2 b85) b20 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b11 : v 11 := u13x1 (d20097 v h) b2 (neg2 b85) (neg2 b172) b138 b60 b548 b544 b59 b3 (neg2 b58) b444 (neg2 b18)
  have b5 : ¬ v 5 := u14x11 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b94 : ¬ v 94 := u10x5 (d18749 v h) b35 (neg2 b102) b443 b289 b19 b444 b337 b27 (neg2 b86)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12) (neg2 b16)

theorem d21028 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 12 ∨ v 3 ∨ v 8 ∨ v 217 ∨ v 81 ∨ v 21 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b95 : ¬ v 95 := u2x1 h.g9.c831 (neg2 b158)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b4 : v 4 := u6x1 (d20094 v h) (neg2 b92) b60 b572 b3 (neg2 b58)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d21029 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b8 : ¬ v 8 := u9x0 (d21015 v h) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b17 : v 17 := u11x0 (d21016 v h) (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b3 : ¬ v 3 := u12x0 (d21021 v h) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b158 : ¬ v 158 := u10x0 (d21028 v h) (neg2 b12) b3 b8 b217 b81 b21 (neg2 b58) b60 (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b34 : ¬ v 34 := u12x0 (d21024 v h) b19 (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b35 : v 35 := u16x0 (d21027 v h) b19 b152 b3 b8 b27 (neg2 b6) (neg2 b102) (neg2 b85) b20 b548 b21 b444 b2 b60 (neg2 b18)
  exact u11x11 (d18443 v h) b34 b3 b158 (neg2 b35) b544 (neg2 b508) b159 (neg2 b85) b78 (neg2 b58) (neg2 b6)

theorem d21030 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b8 : ¬ v 8 := u9x0 (d21015 v h) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b17 : v 17 := u11x0 (d21016 v h) (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b3 : ¬ v 3 := u12x0 (d21021 v h) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443
  have b19 : v 19 := u11x0 (d21029 v h) (neg2 b6) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  exact u2x2 h.g25.c2205 (neg2 b418) b329

theorem d21031 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 6 ∨ ¬ v 85 ∨ v 20 ∨ v 576 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u12x1 (d20944 v h) b17 b184 (neg2 b93) b182 b6 b576 (neg2 b68) b444 (neg2 b58) b443 (neg2 b18)
  have b544 : v 544 := u9x3 (d20943 v h) b4 (neg2 b85) b6 b444 b543 b411 b443 b60
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b281 : v 281 := u2x1 h.g25.c2213 (neg2 b421)
  have b287 : ¬ v 287 := u2x1 h.g25.c2214 (neg2 b421)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d21032 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 6 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 29 ∨ ¬ v 10 ∨ v 59 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b544 : v 544 := u9x3 (d20943 v h) b4 (neg2 b85) b6 b444 b543 b411 b443 b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b602 : ¬ v 602 := u3x0 h.g37.c3332 (neg2 b335) b6
  have b600 : ¬ v 600 := u3x0 h.g37.c3319 (neg2 b64) b12
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b281 : v 281 := u2x1 h.g25.c2213 (neg2 b421)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b99 : ¬ v 99 := u6x4 (d10251 v h) (neg2 b281) b4 b602 b600 b599
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b329 : ¬ v 329 := u2x1 h.g23.c2080 (neg2 b386)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b142 : v 142 := u5x4 (d18938 v h) b2 b143 (neg2 b58) b144
  have b11 : ¬ v 11 := u7x2 (d18001 v h) b329 b12 (neg2 b5) b60 b6 (neg2 b58)
  exact u2x2 h.g9.c787 (neg2 b142) b11

theorem d21033 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b6 : ¬ v 6 := u10x0 (d21030 v h) (neg2 b102) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b17 : v 17 := u10x0 (d21031 v h) b6 (neg2 b85) b20 b576 b21 b444 b2 b60 (neg2 b18)
  have b4 : v 4 := u12x0 (d21032 v h) b6 (neg2 b85) b20 (neg2 b29) (neg2 b10) b59 b21 b444 (neg2 b58) b2 b60
  have b26 : ¬ v 26 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g2.c169 (neg2 b4) (neg2 b17) (neg2 b18)
  have b27 : v 27 := u6x2 (d20635 v h) b26 b608 (neg2 b101) b444 b6
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b35 : ¬ v 35 := u4x1 (d19861 v h) (neg2 b64) (neg2 b508) (neg2 b27)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  exact u3x3 h.g24.c2189 (neg2 b413) (neg2 b317) b16

theorem d21034 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 218 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 94 ∨ ¬ v 172 ∨ ¬ v 137 ∨ v 217 ∨ v 20 ∨ v 576 ∨ ¬ v 29 ∨ ¬ v 10 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b3 : v 3 := u10x1 (d21014 v h) b8 b17 (neg2 b6) b20 b576 b444 b2 b60 (neg2 b18)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b1 : v 1 := u7x0 (d18425 v h) b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u12x12 (d18475 v h) (neg2 b101) (neg2 b137) (neg2 b172) b339 b291 b27 b289 b337 b443 b444 (neg2 b19) (neg2 b18)

theorem d21035 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 95 ∨ v 20 ∨ ¬ v 63 ∨ ¬ v 10 ∨ v 21 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b37 : ¬ v 37 := u3x0 (d18731 v h) (neg2 b8) (neg2 b10)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b287 : ¬ v 287 := u6x1 (d10217 v h) b35 b586 (neg2 b95) b584 b583
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b458 : v 458 := u4x1 (d18769 v h) b457 b20 (neg2 b378)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  exact u4x4 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b52) (neg2 b53)

theorem d21036 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 8 ∨ ¬ v 23 ∨ ¬ v 6 ∨ ¬ v 94 ∨ ¬ v 172 ∨ ¬ v 137 ∨ v 217 ∨ v 20 ∨ v 576 ∨ ¬ v 29 ∨ ¬ v 10 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b218 : v 218 := u16x1 (d21034 v h) b8 b17 (neg2 b6) (neg2 b94) (neg2 b172) (neg2 b137) b217 b20 b576 (neg2 b29) (neg2 b10) b444 b2 b60 (neg2 b18)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d21037 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ v 8 ∨ ¬ v 23 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 94 ∨ ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 21 ∨ v 444 ∨ v 331 ∨ v 283 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : ¬ v 4 := u8x0 (d20921 v h) (neg2 b3) (neg2 b6) (neg2 b63) b21 b444 (neg2 b58) (neg2 b18)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b26 : v 26 := u11x6 (d20350 v h) (neg2 b85) b8 b331 b283 (neg2 b3) b222 (neg2 b17) b4 b20 b411
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b5 : v 5 := u8x0 (d20900 v h) (neg2 b94) b27 b19 (neg2 b101) b444 (neg2 b58) b443
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b582 : v 582 := u9x0 (d17915 v h) b580 b24 b32 (neg2 b101) b27 (neg2 b94) b444 (neg2 b58)
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b317 : ¬ v 317 := u5x0 (d18919 v h) b319 b321 b24 (neg2 b86)
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d21038 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b102 : ¬ v 102 := u9x0 (d21033 v h) (neg2 b85) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b8 : ¬ v 8 := u8x0 (d21035 v h) (neg2 b6) (neg2 b95) b20 (neg2 b63) (neg2 b10) b21 (neg2 b58)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b17 : v 17 := u16x0 (d21036 v h) b8 (neg2 b23) (neg2 b6) (neg2 b94) (neg2 b172) (neg2 b137) b217 b20 b576 (neg2 b29) (neg2 b10) b444 b2 b60 (neg2 b18)
  have b3 : ¬ v 3 := u18x0 (d21037 v h) (neg2 b17) b8 (neg2 b23) (neg2 b86) (neg2 b6) (neg2 b94) (neg2 b85) b20 (neg2 b508) (neg2 b10) b21 b444 b331 b283 (neg2 b58) b443 (neg2 b18)
  have b5 : ¬ v 5 := u14x11 (d20122 v h) b544 b548 (neg2 b172) (neg2 b85) b138 b60 b2 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b6)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b22 : v 22 := u11x0 (d18136 v h) b30 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b14 : ¬ v 14 := u4x1 h.g2.c194 (neg2 b12) (neg2 b22) (neg2 b23)
  have b101 : ¬ v 101 := u8x4 (d20900 v h) b5 (neg2 b94) b27 b19 b444 (neg2 b58) b443
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  exact u4x4 (d18863 v h) b218 b217 b8 b219

theorem d21039 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 13 ∨ v 8 ∨ v 27 ∨ ¬ v 138 ∨ v 20 ∨ v 576 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b87 : v 87 := u6x0 (d20394 v h) b8 b94 (neg2 b19) b20 (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c45 (neg2 b13) (neg2 b19) (neg2 b23)
  exact u9x9 (d18217 v h) (neg2 b138) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)

theorem d21040 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ v 8 ∨ ¬ v 138 ∨ v 20 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b217 : v 217 := u12x5 (d21021 v h) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b5 : v 5 := u9x6 (d18217 v h) (neg2 b138) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b444 (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b353 : ¬ v 353 := u5x0 (d18879 v h) b358 b22 b355 (neg2 b93)
  have b305 : ¬ v 305 := u5x0 (d18878 v h) b310 b22 b307 (neg2 b93)
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  exact u5x5 (d10151 v h) b305 b554 b552 b551 (neg2 b87)

theorem d21041 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b85 : ¬ v 85 := u8x0 (d21038 v h) b20 (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b8 : ¬ v 8 := u9x0 (d21015 v h) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : v 143 := u5x1 (d18938 v h) b2 (neg2 b58) b144 b142
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b17 : v 17 := u11x0 (d21039 v h) (neg2 b13) b8 b27 (neg2 b138) b20 b576 b444 (neg2 b58) b443 (neg2 b18)
  have b3 : ¬ v 3 := u11x0 (d21040 v h) (neg2 b17) b8 (neg2 b138) b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443 (neg2 b18)
  have b4 : v 4 := u6x1 (d20094 v h) (neg2 b92) b60 b572 b3 (neg2 b58)
  have b26 : ¬ v 26 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u9x1 (d20887 v h) b26 b333 b285 (neg2 b101) b331 b283 b411 b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18) (neg2 b24)

theorem d21042 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 194 ∨ v 17 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : v 20 := u7x0 (d21041 v h) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b257 : v 257 := u11x1 (d20977 v h) (neg2 b173) (neg2 b85) (neg2 b6) (neg2 b508) (neg2 b20) b21 b444 b2 b60 (neg2 b18)
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b39 : ¬ v 39 := u3x0 (d18674 v h) (neg2 b23) (neg2 b20)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u5x5 (d18904 v h) b193 b35 b194 b192 b79

theorem d21043 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 17 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b20 : v 20 := u7x0 (d21041 v h) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b173 : ¬ v 173 := u11x0 (d21042 v h) b194 b17 (neg2 b85) (neg2 b6) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b258 : v 258 := u9x3 (d18351 v h) (neg2 b508) b259 b257 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b281 : ¬ v 281 := u6x0 (d18804 v h) b283 b4 (neg2 b85) b286 b285
  have b329 : ¬ v 329 := u6x2 (d18805 v h) (neg2 b85) b331 b4 b334 b333
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d21044 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b20 : v 20 := u7x0 (d21041 v h) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b102 : ¬ v 102 := u10x0 (d21043 v h) b17 (neg2 b85) (neg2 b6) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b258 : v 258 := u9x3 (d18351 v h) (neg2 b508) b259 b257 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b5 : ¬ v 5 := u4x0 h.g0.c45 (neg2 b13) (neg2 b19) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b101 : ¬ v 101 := u12x0 (d18475 v h) (neg2 b137) (neg2 b172) b339 b291 b27 b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  exact u2x2 h.g12.c1081 (neg2 b219) b101

theorem d21045 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 8 ∨ v 33 ∨ v 34 ∨ v 612 ∨ ¬ v 58 ∨ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b323 : ¬ v 323 := u8x1 (d20976 v h) b33 (neg2 b102) b612 b34 (neg2 b58) b2 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b281 : ¬ v 281 := u3x1 h.g23.c2057 (neg2 b374) b2
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  exact u2x2 h.g25.c2227 (neg2 b426) b329

theorem d21046 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 508 ∨ v 59 ∨ v 21 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b102 : ¬ v 102 := u8x0 (d21045 v h) b8 b33 b34 b612 (neg2 b58) b2 b60
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b39 : ¬ v 39 := u3x0 (d18674 v h) (neg2 b23) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c49 (neg2 b13) (neg2 b20) (neg2 b23)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b275 : ¬ v 275 := u5x0 (d19699 v h) (neg2 b323) b33 b612 b584
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b281 : ¬ v 281 := u7x0 (d19701 v h) b584 b614 b586 b612 b583 b34
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b329 : ¬ v 329 := u3x1 h.g23.c2065 (neg2 b375) b2
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  exact u2x2 h.g25.c2227 (neg2 b426) b329

theorem d21047 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 10 ∨ v 59 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b7 : v 7 := u7x1 (d20047 v h) b323 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : ¬ v 43 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b45)
  exact u2x2 h.g23.c2089 (neg2 b389) b43

theorem d21048 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 508 ∨ ¬ v 10 ∨ v 59 ∨ v 21 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b8 : v 8 := u9x0 (d21046 v h) b33 (neg2 b20) (neg2 b508) b59 b21 b2 b60 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18731 v h) (neg2 b8) (neg2 b10)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b323 : v 323 := u9x0 (d21047 v h) (neg2 b8) (neg2 b6) (neg2 b20) (neg2 b10) b59 (neg2 b58) b2 (neg2 b18)
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b281 : ¬ v 281 := u7x0 (d19701 v h) b584 b614 b586 b612 b583 b34
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d21049 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b20 : v 20 := u7x0 (d21041 v h) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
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
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b17 : ¬ v 17 := u10x0 (d21048 v h) (neg2 b6) (neg2 b20) (neg2 b508) (neg2 b10) b59 b21 b2 b60 (neg2 b18)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b85 : ¬ v 85 := u9x1 (d21044 v h) b17 (neg2 b6) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u2x1 (d18981 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b99 : ¬ v 99 := u4x1 (d19000 v h) (neg2 b92) b8 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b88 : ¬ v 88 := u9x1 (d20088 v h) b34 b333 b285 b331 b283 (neg2 b102) b60 b411
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b143 : v 143 := u5x2 (d18214 v h) b2 b142 b144 b69
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b259 : v 259 := u9x1 (d18351 v h) (neg2 b508) b257 b258 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23) (neg2 b24)

theorem d21050 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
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
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b20 : v 20 := u7x0 (d21041 v h) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b6 : ¬ v 6 := u7x0 (d21049 v h) (neg2 b508) b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b323 : v 323 := u7x0 (d20975 v h) (neg2 b24) (neg2 b20) b59 (neg2 b58) b2 (neg2 b18)
  have b33 : v 33 := u8x0 (d20976 v h) (neg2 b323) (neg2 b102) b612 b34 (neg2 b58) b2 b60
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b4 : ¬ v 4 := u12x1 (d20944 v h) b17 b184 (neg2 b93) b182 b6 b576 (neg2 b68) b444 (neg2 b58) b443 (neg2 b18)
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b544 : v 544 := u9x3 (d20943 v h) b4 (neg2 b85) b6 b444 b543 b411 b443 b60
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  exact u4x4 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20) (neg2 b23)

theorem d21051 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 85 ∨ v 4 ∨ v 508 ∨ ¬ v 10 ∨ ¬ v 58 ∨ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b509 : v 509 := u11x0 (d19024 v h) b4 b508 b612 (neg2 b378) (neg2 b102) (neg2 b85) b34 b544 b8 b507
  have b33 : v 33 := u8x2 (d21045 v h) (neg2 b102) b8 b34 b612 (neg2 b58) b2 b60
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b347 : ¬ v 347 := u5x2 (d17377 v h) b37 (neg2 b299) (neg2 b102) b612
  exact u9x9 (d13822 v h) b508 b612 b347 b37 b34 (neg2 b102) b411 b507 b60

theorem d21052 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 85 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b3 : v 3 := u10x1 (d21014 v h) b8 b17 (neg2 b6) b20 b576 b444 b2 b60 (neg2 b18)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : v 34 := u12x0 (d21051 v h) b612 (neg2 b102) (neg2 b3) b8 (neg2 b85) b4 b508 (neg2 b10) (neg2 b58) b2 b60
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b173 : ¬ v 173 := u13x0 (d21006 v h) (neg2 b34) b79 b17 (neg2 b6) (neg2 b102) (neg2 b85) b20 b576 b444 (neg2 b58) b443 (neg2 b18)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b29 : ¬ v 29 := u16x10 (d21036 v h) b17 b8 (neg2 b23) (neg2 b6) (neg2 b94) (neg2 b172) (neg2 b137) b217 b20 b576 (neg2 b10) b444 b2 b60 (neg2 b18)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b219 : v 219 := u6x3 (d17957 v h) b8 b136 b218 (neg2 b208) (neg2 b68)
  exact u2x2 h.g12.c1081 (neg2 b219) b101

theorem d21053 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 32 ∨ v 8 ∨ v 217 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 19 ∨ v 576 ∨ ¬ v 10 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b16 : ¬ v 16 := u4x1 h.g2.c221 (neg2 b10) (neg2 b29) (neg2 b32)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  exact u4x4 (d18863 v h) b218 b217 b8 b219

theorem d21054 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 85 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b612 : v 612 := u12x0 (d21052 v h) (neg2 b102) b8 (neg2 b85) b17 (neg2 b6) b20 b21 b444 b2 b60 (neg2 b18)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b173 : ¬ v 173 := u12x0 (d21053 v h) (neg2 b32) b8 b217 b17 (neg2 b6) (neg2 b19) b576 (neg2 b10) b444 (neg2 b58) b443
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b367 : ¬ v 367 := u2x0 h.g22.c1994 (neg2 b66)
  have b319 : ¬ v 319 := u2x0 h.g18.c1622 (neg2 b66)
  have b3 : v 3 := u10x1 (d21014 v h) b8 b17 (neg2 b6) b20 b576 b444 b2 b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b94 : v 94 := u12x4 (d20822 v h) b20 b373 b87 (neg2 b3) (neg2 b19) b508 b21 b444 (neg2 b6) b2 (neg2 b376)
  have b23 : ¬ v 23 := u16x2 (d21036 v h) b17 b8 (neg2 b6) (neg2 b94) (neg2 b172) (neg2 b137) b217 b20 b576 (neg2 b29) (neg2 b10) b444 b2 b60 (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  exact u10x10 (d18096 v h) (neg2 b24) (neg2 b26) (neg2 b19) (neg2 b94) b319 b367 (neg2 b102) (neg2 b85) (neg2 b6) (neg2 b18)

theorem d21055 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 8 ∨ ¬ v 85 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b612 : v 612 := u12x0 (d21052 v h) (neg2 b102) b8 (neg2 b85) b17 (neg2 b6) b20 b21 b444 b2 b60 (neg2 b18)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b173 : ¬ v 173 := u12x0 (d21053 v h) (neg2 b32) b8 b217 b17 (neg2 b6) (neg2 b19) b576 (neg2 b10) b444 (neg2 b58) b443
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b29 : ¬ v 29 := u12x0 (d21054 v h) (neg2 b102) b8 (neg2 b85) b17 (neg2 b6) b20 b21 b444 b2 b60 (neg2 b18)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d21056 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 85 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b3 : v 3 := u10x1 (d21014 v h) b8 b17 (neg2 b6) b20 b576 b444 b2 b60 (neg2 b18)
  have b102 : ¬ v 102 := u11x0 (d21055 v h) b8 (neg2 b85) b17 (neg2 b6) b20 b21 b444 b2 b60 (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b173 : ¬ v 173 := u3x2 (d11414 v h) (neg2 b243) (neg2 b19)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b23 : ¬ v 23 := u16x2 (d21036 v h) b17 b8 (neg2 b6) (neg2 b94) (neg2 b172) (neg2 b137) b217 b20 b576 (neg2 b29) (neg2 b10) b444 b2 b60 (neg2 b18)
  have b218 : v 218 := u16x1 (d21034 v h) b8 b17 (neg2 b6) (neg2 b94) (neg2 b172) (neg2 b137) b217 b20 b576 (neg2 b29) (neg2 b10) b444 b2 b60 (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b81 : v 81 := u5x1 (d18780 v h) b257 b21 b258 b259
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  exact u8x8 (d18419 v h) b39 b584 (neg2 b95) b35 b508 (neg2 b58) b443 b444

theorem d21058 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 86 ∨ v 17 ∨ v 20 ∨ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b323 : ¬ v 323 := u9x1 (d17407 v h) b17 (neg2 b509) (neg2 b86) b547 b575 b548 b576 b444
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d21059 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 17 ∨ v 20 ∨ v 508 ∨ v 59 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b509 : ¬ v 509 := u6x0 (d21058 v h) (neg2 b86) b17 b20 b444 (neg2 b58)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b275 : ¬ v 275 := u9x1 (d17389 v h) b17 b509 (neg2 b86) b443 b548 b507 b444 b508
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d21060 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b86 : ¬ v 86 := u8x0 (d21059 v h) b17 b20 b508 b59 b444 (neg2 b58) b443
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b3 : v 3 := u10x1 (d21014 v h) b8 b17 (neg2 b6) b20 b576 b444 b2 b60 (neg2 b18)
  have b85 : ¬ v 85 := u10x1 (d21056 v h) b8 b17 (neg2 b6) b20 b21 b444 b2 b60 (neg2 b18)
  have b87 : v 87 := u6x0 (d20394 v h) b8 b94 (neg2 b19) b20 (neg2 b6)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u11x0 (d20879 v h) b327 b279 b94 (neg2 b19) (neg2 b3) (neg2 b101) b25 (neg2 b6) b20 (neg2 b58)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : ¬ v 138 := u9x0 (d18217 v h) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  exact u4x4 (d15548 v h) b2 b137 (neg2 b58) b138

theorem d21061 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b86 : ¬ v 86 := u8x0 (d21059 v h) b17 b20 b508 b59 b444 (neg2 b58) b443
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b8 : v 8 := u9x0 (d21060 v h) b17 (neg2 b6) b20 b21 b444 b2 b60 (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b612 : v 612 := u9x5 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 (neg2 b10) b21 (neg2 b58)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  exact u4x4 h.g5.c448 (neg2 b31) (neg2 b32) (neg2 b39) (neg2 b40)

theorem d21062 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 3 ∨ v 4 ∨ ¬ v 58 ∨ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  exact u2x2 h.g25.c2205 (neg2 b418) b329

theorem d21063 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 102 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 20 ∨ v 508 ∨ ¬ v 10 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b37 : ¬ v 37 := u3x0 (d18731 v h) (neg2 b8) (neg2 b10)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b88 : ¬ v 88 := u10x0 (d18752 v h) b301 b349 b507 b303 b351 b352 b304 b508 b37
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b612 : v 612 := u9x5 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 (neg2 b10) b21 (neg2 b58)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  exact u4x4 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19) (neg2 b24)

theorem d21064 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 15 ∨ v 258 ∨ v 257 ∨ ¬ v 102 ∨ ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 19 ∨ v 20 ∨ v 508 ∨ ¬ v 10 ∨ v 21 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b612 : v 612 := u9x5 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 (neg2 b10) b21 (neg2 b58)
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  exact u4x4 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19) (neg2 b24)

theorem d21065 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 20 ∨ v 508 ∨ ¬ v 10 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b37 : ¬ v 37 := u3x0 (d18731 v h) (neg2 b8) (neg2 b10)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b173 : ¬ v 173 := u11x0 (d21063 v h) (neg2 b102) (neg2 b8) (neg2 b6) b20 b508 (neg2 b10) b21 b444 (neg2 b58) b443
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b95 : ¬ v 95 := u10x1 (d18747 v h) b304 b301 b349 b37 b21 b352 b508 (neg2 b86) b507
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b61 : v 61 := u13x0 (d21064 v h) (neg2 b15) b258 b257 (neg2 b102) (neg2 b8) (neg2 b6) (neg2 b19) b20 b508 (neg2 b10) b21 (neg2 b58)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  exact u10x10 (d20451 v h) b37 b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507

theorem d21066 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b17 : v 17 := u8x0 (d21061 v h) (neg2 b6) b20 b21 b444 b2 b60 (neg2 b18)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b8 : v 8 := u6x0 (d21062 v h) b3 b4 (neg2 b58) b2 b60
  have b37 : ¬ v 37 := u3x0 (d18731 v h) (neg2 b8) (neg2 b10)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b102 : ¬ v 102 := u10x0 (d21065 v h) (neg2 b8) (neg2 b6) b20 b508 (neg2 b10) b21 b444 (neg2 b58) b443
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b173 : ¬ v 173 := u3x2 (d11414 v h) (neg2 b243) (neg2 b19)
  have b63 : ¬ v 63 := u8x4 (d21035 v h) (neg2 b8) (neg2 b6) (neg2 b95) b20 (neg2 b10) b21 (neg2 b58)
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b304 : v 304 := u6x5 (d18779 v h) (neg2 b299) b303 b301 b21 (neg2 b86)
  have b44 : ¬ v 44 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b43)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b103 : v 103 := u2x1 h.g17.c1506 (neg2 b304)
  have b616 : ¬ v 616 := u2x0 (d18702 v h) b44
  exact u4x4 (d10468 v h) b41 (neg2 b323) (neg2 b103) b616

theorem d21067 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b6 : ¬ v 6 := u7x0 (d21066 v h) b20 b21 b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b17 : v 17 := u10x0 (d21031 v h) b6 (neg2 b85) b20 b576 b21 b444 b2 b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b4 : v 4 := u12x0 (d21032 v h) b6 (neg2 b85) b20 (neg2 b29) (neg2 b10) b59 b21 b444 (neg2 b58) b2 b60
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g2.c169 (neg2 b4) (neg2 b17) (neg2 b18)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b34 : ¬ v 34 := u3x1 (d18685 v h) (neg2 b4) (neg2 b8)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  exact u5x5 (d17465 v h) b614 (neg2 b374) (neg2 b509) (neg2 b102) b612

theorem d21072 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 17 ∨ v 21 ∨ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d21073 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 508 ∨ v 59 ∨ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b299 : ¬ v 299 := u5x0 (d21072 v h) b17 b21 b444 (neg2 b58)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d21074 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b69 : ¬ v 69 := u6x0 (d20843 v h) b21 b444 b2 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b10 : v 10 := u6x0 (d21005 v h) b21 b444 b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u6x0 (d21050 v h) b21 b444 b2 b60 (neg2 b18)
  have b20 : v 20 := u6x0 (d21067 v h) b21 b444 b2 b60 (neg2 b18)
  have b17 : v 17 := u7x0 (d21073 v h) b508 b59 b21 b444 (neg2 b58) b443
  have b63 : v 63 := u8x0 (d19287 v h) b21 (neg2 b376) b443 (neg2 b18) (neg2 b20) b444 (neg2 b17)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b19 : v 19 := u6x2 (d20219 v h) (neg2 b63) b508 b21 (neg2 b58) b444
  have b5 : v 5 := u7x1 (d17801 v h) b33 b508 b444 b21 (neg2 b58) b443
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b323 : v 323 := u7x0 (d20047 v h) b7 b2 (neg2 b58) b59 (neg2 b20) (neg2 b18)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b8 : v 8 := u10x4 (d17381 v h) (neg2 b323) (neg2 b509) (neg2 b18) (neg2 b68) b2 (neg2 b20) b7 (neg2 b378) b444
  have b37 : v 37 := u6x3 (d19698 v h) (neg2 b299) b586 b583 (neg2 b63) b614
  exact u3x3 (d18731 v h) (neg2 b37) (neg2 b8) (neg2 b10)

theorem d21075 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 79 ∨ ¬ v 6 ∨ v 8 ∨ v 20 ∨ v 17 ∨ ¬ v 29 ∨ ¬ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b87 : v 87 := u6x0 (d20394 v h) b8 b94 (neg2 b19) b20 (neg2 b6)
  have b187 : v 187 := u7x2 (d20032 v h) (neg2 b21) b79 b189 (neg2 b23) (neg2 b19) (neg2 b29)
  exact u2x2 h.g11.c952 (neg2 b187) (neg2 b87)

theorem d21076 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 217 ∨ v 222 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 19 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d21077 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 8 ∨ v 20 ∨ v 17 ∨ ¬ v 29 ∨ ¬ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b69 : ¬ v 69 := u6x0 (d20232 v h) b26 b2 (neg2 b58) b444 (neg2 b6)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b173 : ¬ v 173 := u11x0 (d21075 v h) b79 (neg2 b6) b8 b20 b17 (neg2 b29) (neg2 b21) b444 (neg2 b58) b443
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : v 101 := u7x0 (d21076 v h) b217 b222 (neg2 b6) b8 (neg2 b19) b20
  have b94 : v 94 := u6x2 (d20394 v h) b87 b8 (neg2 b19) b20 (neg2 b6)
  exact u8x8 (d18108 v h) b26 b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411

theorem d21078 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 27 ∨ v 26 ∨ v 608 ∨ v 444 ∨ v 136 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u4x0 (d17861 v h) b26 b136 b6
  have b101 : ¬ v 101 := u6x3 (d20635 v h) b26 b608 b27 b444 b6
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  exact u3x3 (d18930 v h) b101 b208 b207

theorem d21079 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 102 ∨ v 20 ∨ v 17 ∨ ¬ v 508 ∨ ¬ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b6 : v 6 := u7x0 (d21078 v h) b27 b26 b608 b444 b136 b443
  have b69 : ¬ v 69 := u6x0 (d20232 v h) b26 b2 (neg2 b58) b444 (neg2 b6)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b10 : ¬ v 10 := u4x1 h.g2.c183 (neg2 b6) (neg2 b19) (neg2 b21)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b187 : v 187 := u7x2 (d20032 v h) (neg2 b21) b79 b189 (neg2 b23) (neg2 b19) (neg2 b29)
  have b87 : ¬ v 87 := u2x1 h.g11.c952 (neg2 b187)
  have b5 : ¬ v 5 := u6x3 (d20355 v h) b94 b87 (neg2 b19) b20 (neg2 b6)
  have b137 : ¬ v 137 := u13x3 (d20883 v h) b94 b87 (neg2 b18) (neg2 b19) (neg2 b102) (neg2 b6) b81 b20 b10 b444 (neg2 b58) b443
  have b138 : ¬ v 138 := u12x0 (d18465 v h) b81 b208 b27 b20 (neg2 b58) b444 (neg2 b19) b5 (neg2 b18) (neg2 b6) b10
  exact u4x4 (d15548 v h) b2 b137 (neg2 b58) b138

theorem d21080 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 218 ∨ v 219 ∨ ¬ v 94 ∨ ¬ v 172 ∨ ¬ v 102 ∨ ¬ v 3 ∨ v 59 ∨ ¬ v 6 ∨ v 27 ∨ v 17 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  exact u16x16 (d20405 v h) b27 (neg2 b102) b218 (neg2 b172) b59 (neg2 b94) b219 b17 (neg2 b3) b289 b337 b5 (neg2 b377) b444 b443 (neg2 b6)

theorem d21081 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 3 ∨ v 20 ∨ v 17 ∨ ¬ v 508 ∨ ¬ v 21 ∨ v 444 ∨ ¬ v 58 ∨ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b6 : v 6 := u7x0 (d21078 v h) b27 b26 b608 b444 b136 b443
  have b69 : ¬ v 69 := u6x0 (d20232 v h) b26 b2 (neg2 b58) b444 (neg2 b6)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b8 : v 8 := u10x1 (d21077 v h) (neg2 b6) b20 b17 (neg2 b29) (neg2 b21) b444 (neg2 b58) b2 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c183 (neg2 b6) (neg2 b19) (neg2 b21)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : ¬ v 173 := u10x0 (d21079 v h) (neg2 b102) b20 b17 (neg2 b508) (neg2 b21) b444 (neg2 b58) b2 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b94 : v 94 := u13x0 (d20883 v h) b87 (neg2 b18) (neg2 b137) (neg2 b19) (neg2 b102) (neg2 b6) b81 b20 b10 b444 (neg2 b58) b443
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b5 : v 5 := u14x0 (d21080 v h) b218 b219 (neg2 b94) (neg2 b172) (neg2 b102) (neg2 b3) b59 (neg2 b6) b27 b17 b444 (neg2 b58) b443
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  exact u4x4 (d18868 v h) b213 b7 b214 b212

theorem d21082 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 17 ∨ ¬ v 508 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u5x0 (d21074 v h) b444 b2 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b6 : v 6 := u7x0 (d21078 v h) b27 b26 b608 b444 b136 b443
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g2.c183 (neg2 b6) (neg2 b19) (neg2 b21)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b3 : v 3 := u11x1 (d20908 v h) b17 (neg2 b6) b572 b544 b20 b576 b444 b2 b60 (neg2 b18)
  have b102 : ¬ v 102 := u10x0 (d21081 v h) (neg2 b3) b20 b17 (neg2 b508) (neg2 b21) b444 (neg2 b58) b2 (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d21083 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 26 ∨ v 444 ∨ ¬ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b6 : ¬ v 6 := u6x5 (d20232 v h) (neg2 b69) b26 b2 (neg2 b58) b444
  exact u2x2 (d17942 v h) (neg2 b138) b6

theorem d21090 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 8 ∨ ¬ v 17 ∨ ¬ v 21 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  exact u6x6 (d21062 v h) b8 b3 b4 (neg2 b58) b2 b60

theorem d21096 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 24 ∨ v 40 ∨ ¬ v 102 ∨ v 247 ∨ ¬ v 86 ∨ v 612 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  exact u8x8 (d20873 v h) b15 b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)

theorem d21100 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 253 ∨ ¬ v 101 ∨ v 223 ∨ v 3 ∨ v 10 ∨ v 20 ∨ ¬ v 68 ∨ v 26 ∨ ¬ v 508 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u11x1 (d20851 v h) (neg2 b16) b26 b3 (neg2 b85) (neg2 b101) (neg2 b508) b10 (neg2 b68) (neg2 b58) (neg2 b18)
  have b4 : v 4 := u13x1 (d18527 v h) b26 (neg2 b16) b608 (neg2 b63) (neg2 b85) b3 b544 (neg2 b68) b543 b411 (neg2 b101) b10
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  exact u2x2 h.g12.c1091 (neg2 b222) b22

theorem d21106 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 16 ∨ ¬ v 101 ∨ ¬ v 85 ∨ v 3 ∨ v 4 ∨ v 25 ∨ v 608 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  exact u3x3 h.g31.c2742 (neg2 b546) (neg2 b365) b16

theorem d21118 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 24 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 94 ∨ v 247 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 612 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b40 : v 40 := u8x2 (d21096 v h) b15 b24 (neg2 b102) b247 (neg2 b86) b612 (neg2 b58)
  have b32 : ¬ v 32 := u4x1 h.g5.c447 (neg2 b30) (neg2 b38) (neg2 b40)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  exact u8x8 (d20873 v h) b15 b369 b321 b24 (neg2 b102) (neg2 b86) b612 (neg2 b58)

theorem d21121 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 94 ∨ v 3 ∨ v 25 ∨ v 26 ∨ v 580 ∨ v 579 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b281 : ¬ v 281 := u6x0 (d10213 v h) b26 b582 b579 (neg2 b94) b580
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d21122 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 59 ∨ ¬ v 21 ∨ ¬ v 379 ∨ v 2 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d21123 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 323 ∨ v 25 ∨ v 26 ∨ v 580 ∨ v 608 ∨ v 207 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b94 : ¬ v 94 := u8x1 (d21121 v h) (neg2 b323) b3 b25 b26 b580 b579 b60
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : ¬ v 101 := u6x4 (d10269 v h) (neg2 b281) b26 b610 b608 b607
  exact u3x3 (d18930 v h) b101 b208 b207

theorem d21124 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b21 : v 21 := u5x0 (d21074 v h) b444 b2 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b69 : ¬ v 69 := u5x0 (d21083 v h) b26 b444 (neg2 b58) b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b20 : ¬ v 20 := u6x2 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b68) b444 (neg2 b18)
  have b17 : v 17 := u7x1 (d21082 v h) b20 (neg2 b508) b444 b2 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b323 : v 323 := u7x0 (d21122 v h) b59 (neg2 b21) (neg2 b379) b2 (neg2 b376) (neg2 b18)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b275 : ¬ v 275 := u7x1 (d19578 v h) b610 b207 b580 b582 b25 b608
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d21126 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 10 ∨ v 508 ∨ ¬ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u3x3 h.g23.c2068 (neg2 b375) (neg2 b347) b9

theorem d21127 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 508 ∨ ¬ v 58 ∨ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b413 : ¬ v 413 := u5x0 (d21126 v h) b10 b508 (neg2 b58) b2
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d21128 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 19 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u5x0 (d21124 v h) b444 b2 b60 (neg2 b18)
  have b10 : v 10 := u5x0 (d21127 v h) b508 (neg2 b58) b2 b60
  have b21 : v 21 := u5x0 (d21074 v h) b444 b2 b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b17 : v 17 := u5x1 (d20243 v h) b20 b19 (neg2 b58) b444
  have b69 : ¬ v 69 := u7x4 (d20818 v h) b19 b576 b373 b444 b2 (neg2 b376)
  have b8 : v 8 := u7x1 (d21090 v h) (neg2 b10) (neg2 b17) (neg2 b21) b2 b60 (neg2 b18)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b323 : v 323 := u7x0 (d21122 v h) b59 (neg2 b21) (neg2 b379) b2 (neg2 b376) (neg2 b18)
  have b275 : ¬ v 275 := u5x0 (d19910 v h) (neg2 b323) (neg2 b8) b508 b60
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d21129 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ v 444 ∨ v 607 ∨ ¬ v 379 ∨ v 2 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b323 : v 323 := u7x0 (d21122 v h) b59 (neg2 b21) (neg2 b379) b2 (neg2 b376) (neg2 b18)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10268 v h) b27 (neg2 b287) b610 b608 (neg2 b101) b607

theorem d21130 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b21 : v 21 := u5x0 (d21074 v h) b444 b2 b60 (neg2 b18)
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u5x0 (d21124 v h) b444 b2 b60 (neg2 b18)
  have b10 : v 10 := u5x0 (d21127 v h) b508 (neg2 b58) b2 b60
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b20 : v 20 := u6x0 (d21128 v h) b19 b444 b2 b60 (neg2 b18)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b17 : ¬ v 17 := u7x2 (d21090 v h) (neg2 b10) b8 (neg2 b21) b2 b60 (neg2 b18)
  have b3 : v 3 := u6x1 (d21062 v h) b8 b4 (neg2 b58) b2 b60
  have b208 : v 208 := u13x0 (d21129 v h) (neg2 b3) b17 (neg2 b20) (neg2 b6) (neg2 b10) (neg2 b21) b444 b607 (neg2 b379) b2 (neg2 b376) (neg2 b18)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b323 : v 323 := u7x0 (d21122 v h) b59 (neg2 b21) (neg2 b379) b2 (neg2 b376) (neg2 b18)
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b53 : ¬ v 53 := u9x0 (d17613 v h) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  exact u2x2 h.g24.c2114 (neg2 b398) b53

theorem d21131 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : v 21 := u5x0 (d21074 v h) b444 b2 b60 (neg2 b18)
  have b508 : ¬ v 508 := u5x0 (d21124 v h) b444 b2 b60 (neg2 b18)
  have b10 : v 10 := u5x0 (d21127 v h) b508 (neg2 b58) b2 b60
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b6 : ¬ v 6 := u5x0 (d21130 v h) b444 b2 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b544 : v 544 := u9x3 (d20943 v h) b4 (neg2 b85) b6 b444 b543 b411 b443 b60
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b19 : v 19 := u6x1 (d21128 v h) b20 b444 b2 b60 (neg2 b18)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  exact u6x6 (d20635 v h) b26 b608 b27 (neg2 b101) b444 b6

theorem d21132 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b275 : v 275 := u6x0 (d18359 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b33 : v 33 := u6x2 (d9495 v h) (neg2 b323) (neg2 b275) b37 b9 (neg2 b379)
  have b17 : v 17 := u6x0 (d16281 v h) b576 b548 (neg2 b275) (neg2 b323) (neg2 b68)
  exact u3x3 (d18721 v h) (neg2 b33) (neg2 b17) (neg2 b20)

theorem d21136 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 508 ∨ v 34 ∨ ¬ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b374 : ¬ v 374 := u3x0 h.g23.c2057 (neg2 b281) b2
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u3x3 h.g23.c2068 (neg2 b375) (neg2 b347) b9

theorem d21137 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b58 : v 58 := u4x0 (d20840 v h) b2 b60 (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b444 : v 444 := u4x0 (d21131 v h) b2 b60 (neg2 b18)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b69 : ¬ v 69 := u4x0 (d20297 v h) b2 b411 (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b508 : ¬ v 508 := u6x0 (d21132 v h) (neg2 b68) (neg2 b444) (neg2 b379) (neg2 b376) (neg2 b18)
  have b281 : ¬ v 281 := u5x0 (d21136 v h) b508 b34 (neg2 b58) b2
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d21138 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 539 ∨ v 11 ∨ ¬ v 93 ∨ ¬ v 84 ∨ v 17 ∨ v 576 ∨ v 444 ∨ v 540 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b542 : v 542 := u5x1 (d10127 v h) b305 b540 b539 (neg2 b84)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g31.c2697 (neg2 b542) (neg2 b335) b5

theorem d21139 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 11 ∨ ¬ v 93 ∨ ¬ v 84 ∨ v 17 ∨ v 576 ∨ v 444 ∨ ¬ v 63 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b374 : ¬ v 374 := u11x0 (d21138 v h) b539 b11 (neg2 b93) (neg2 b84) b17 b576 b444 b540 (neg2 b2) (neg2 b18)
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  exact u7x7 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 b542 (neg2 b84) (neg2 b19)

theorem d21140 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 94 ∨ v 27 ∨ v 375 ∨ v 337 ∨ v 289 ∨ v 79 ∨ v 192 ∨ ¬ v 93 ∨ v 247 ∨ v 17 ∨ v 208 ∨ v 8 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b87 : ¬ v 87 := u9x0 (d18757 v h) b339 b289 b444 b291 b27 b337 (neg2 b101) b443
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b7 : v 7 := u13x0 (d20278 v h) b8 b375 b374 b339 b291 b94 b27 (neg2 b101) b443 b444 (neg2 b5) (neg2 b6)
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b35 : ¬ v 35 := u3x0 (d18652 v h) (neg2 b5) (neg2 b7)
  exact u5x5 (d18904 v h) b193 b35 b194 b192 b79

theorem d21141 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 375 ∨ v 11 ∨ v 192 ∨ ¬ v 173 ∨ ¬ v 84 ∨ v 17 ∨ v 208 ∨ v 8 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b379 : ¬ v 379 := u10x0 (d21139 v h) b11 (neg2 b93) (neg2 b84) b17 b576 b444 (neg2 b63) (neg2 b2) (neg2 b18)
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b19 : v 19 := u19x0 (d21140 v h) b94 b27 b375 b337 b289 b79 b192 (neg2 b93) b247 b17 b208 b8 (neg2 b6) b20 b444 (neg2 b508) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  exact u11x11 (d21138 v h) (neg2 b374) b539 b11 (neg2 b93) (neg2 b84) b17 b576 b444 b540 (neg2 b2) (neg2 b18)

theorem d21142 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 79 ∨ v 192 ∨ ¬ v 69 ∨ v 208 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 20 ∨ v 81 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b91 : v 91 := u8x4 (d19575 v h) (neg2 b35) b25 b119 b33 b124 (neg2 b27) b58
  have b248 : v 248 := u5x3 (d18775 v h) b249 b9 b247 b81
  exact u2x2 h.g13.c1203 (neg2 b248) (neg2 b91)

theorem d21143 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 208 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b379 : ¬ v 379 := u10x0 (d21139 v h) b11 (neg2 b93) (neg2 b84) b17 b576 b444 (neg2 b63) (neg2 b2) (neg2 b18)
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b27 : ¬ v 27 := u12x0 (d21142 v h) b79 b192 (neg2 b69) b208 (neg2 b3) (neg2 b6) b20 b81 b58 (neg2 b2) (neg2 b18)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b375 : v 375 := u15x1 (d21141 v h) b27 b11 b192 (neg2 b173) (neg2 b84) b17 b208 b8 (neg2 b6) b20 b444 (neg2 b508) (neg2 b2) (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b19 : v 19 := u7x5 (d12003 v h) (neg2 b323) b576 b444 b17 b575 (neg2 b93)
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b539 : v 539 := u6x4 (d10129 v h) b5 (neg2 b287) b542 b540 (neg2 b84)
  exact u3x3 h.g30.c2672 (neg2 b539) (neg2 b377) b5

theorem d21144 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 5 ∨ ¬ v 138 ∨ ¬ v 173 ∨ v 136 ∨ v 571 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 3 ∨ v 21 ∨ v 10 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b94 : ¬ v 94 := u5x0 (d13751 v h) (neg2 b2) (neg2 b138) (neg2 b5) (neg2 b173)
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  exact u20x20 (d20246 v h) b443 (neg2 b508) b20 b571 b575 (neg2 b102) b8 b94 (neg2 b2) (neg2 b138) (neg2 b173) b136 (neg2 b3) (neg2 b17) b21 b444 (neg2 b5) (neg2 b18) (neg2 b6) b10

theorem d21145 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 79 ∨ v 187 ∨ ¬ v 70 ∨ ¬ v 17 ∨ v 189 ∨ v 8 ∨ ¬ v 3 ∨ v 21 ∨ v 10 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  exact u15x15 (d20249 v h) (neg2 b508) (neg2 b31) b20 b575 (neg2 b376) b8 (neg2 b3) (neg2 b70) (neg2 b17) b21 b444 (neg2 b5) (neg2 b18) (neg2 b6) b10

theorem d21146 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 8 ∨ ¬ v 3 ∨ v 21 ∨ v 10 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b17 : v 17 := u11x0 (d21143 v h) b208 b8 (neg2 b3) (neg2 b6) b20 b444 (neg2 b508) b58 (neg2 b2) (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b587 : ¬ v 587 := u4x0 (d11530 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b136 : ¬ v 136 := u2x1 h.g40.c3566 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d13751 v h) (neg2 b2) (neg2 b138) (neg2 b5) (neg2 b173)
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b379 : ¬ v 379 := u18x0 (d21144 v h) (neg2 b5) (neg2 b138) (neg2 b173) b136 b571 (neg2 b17) (neg2 b102) b8 (neg2 b3) b21 b10 (neg2 b6) b20 b444 (neg2 b508) (neg2 b2) (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b27 : v 27 := u16x0 (d21145 v h) b79 b187 (neg2 b70) (neg2 b17) b189 b8 (neg2 b3) b21 b10 (neg2 b6) b20 b444 (neg2 b508) (neg2 b376) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b31 : v 31 := u10x5 (d18260 v h) b333 (neg2 b87) b608 b283 b331 b26 b152 (neg2 b101) b587
  have b411 : v 411 := u9x7 (d20887 v h) b26 (neg2 b87) b333 b285 (neg2 b101) b331 b283 b60
  have b575 : v 575 := u15x3 (d20249 v h) (neg2 b508) (neg2 b31) b20 (neg2 b376) b8 (neg2 b3) (neg2 b70) (neg2 b17) b21 b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  exact u3x3 h.g24.c2171 (neg2 b411) (neg2 b381) b14

theorem d21147 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr z)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21148 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b3 : ¬ v 3 := u11x3 (d21143 v h) b17 b208 b8 (neg2 b6) b20 b444 (neg2 b508) b58 (neg2 b2) (neg2 b18)
  have b138 : v 138 := u3x2 (d20706 v h) b68 b3
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b107 : v 107 := u5x1 (d18945 v h) b109 b108 b3 b58
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b4 : ¬ v 4 := u4x0 h.g2.c179 (neg2 b12) (neg2 b18) (neg2 b22)
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b275 : ¬ v 275 := u6x0 (d20093 v h) (neg2 b92) b4 b60 b572 b3
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b27 : v 27 := u15x0 (d21141 v h) b375 b11 b192 (neg2 b173) (neg2 b84) b17 b208 b8 (neg2 b6) b20 b444 (neg2 b508) (neg2 b2) (neg2 b18)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  exact u2x2 (d18709 v h) b30 (neg2 b64)

theorem d21149 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b379 : ¬ v 379 := u10x0 (d21139 v h) b11 (neg2 b93) (neg2 b84) b17 b576 b444 (neg2 b63) (neg2 b2) (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b8 : v 8 := u9x0 (d21148 v h) b17 (neg2 b6) b20 b444 (neg2 b508) b58 b60 (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b222 : v 222 := u8x3 (d19100 v h) (neg2 b193) b20 b81 (neg2 b2) (neg2 b18) b247 b9
  have b249 : v 249 := u5x0 (d18775 v h) b9 b247 b248 b81
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b39)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b32 : v 32 := u7x3 (d18035 v h) b24 b319 b367 b20 (neg2 b102) (neg2 b93)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b323 : ¬ v 323 := u9x1 (d10541 v h) b17 b33 (neg2 b102) (neg2 b93) b612 b24 b575 b576
  have b1 : ¬ v 1 := u4x0 h.g0.c63 (neg2 b15) (neg2 b25) (neg2 b32)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b275 : ¬ v 275 := u6x0 (d18942 v h) b277 (neg2 b84) b279 b280 b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b21 : v 21 := u5x2 (d18780 v h) b257 b81 b258 b259
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  exact u2x2 h.g30.c2653 b380 b64

theorem d21150 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 379 ∨ v 14 ∨ ¬ v 31 ∨ v 280 ∨ v 25 ∨ ¬ v 87 ∨ ¬ v 91 ∨ v 1 ∨ ¬ v 63 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b277 : v 277 := u6x2 (d18943 v h) (neg2 b87) (neg2 b275) b25 b280 b279
  have b570 : v 570 := u5x2 (d10480 v h) (neg2 b275) b1 b568 (neg2 b91)
  have b47 : ¬ v 47 := u4x3 h.g5.c472 (neg2 b29) (neg2 b31) (neg2 b45)
  have b82 : v 82 := u2x1 h.g15.c1304 (neg2 b277)
  have b359 : v 359 := u2x1 h.g34.c2991 (neg2 b570)
  have b437 : ¬ v 437 := u2x0 h.g25.c2259 b47
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  exact u5x5 (d9920 v h) b60 (neg2 b381) b438 b14 b437

theorem d21151 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 14 ∨ ¬ v 31 ∨ v 25 ∨ v 27 ∨ v 21 ∨ ¬ v 87 ∨ v 19 ∨ ¬ v 91 ∨ v 1 ∨ ¬ v 101 ∨ v 576 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 93 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b323 : v 323 := u11x0 (d21150 v h) (neg2 b379) b14 (neg2 b31) b280 b25 (neg2 b87) (neg2 b91) b1 (neg2 b63) b60
  have b570 : ¬ v 570 := u3x0 h.g34.c2992 (neg2 b323) b1
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b15 : v 15 := u6x0 (d10190 v h) (neg2 b317) b570 b567 b568 (neg2 b91)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  exact u6x6 (d10205 v h) b24 (neg2 b317) b576 b578 b575 (neg2 b93)

theorem d21152 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 8 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : v 17 := u8x0 (d21149 v h) (neg2 b6) b20 b444 (neg2 b508) b58 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b117 : ¬ v 117 := u2x0 h.g7.c676 (neg2 b87)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b10 : v 10 := u12x4 (d21146 v h) b208 b8 (neg2 b3) b21 (neg2 b6) b20 b444 (neg2 b508) b58 b60 (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b118 : v 118 := u5x2 (d18940 v h) b117 b25 b119 b58
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b379 : ¬ v 379 := u17x0 (d21151 v h) b14 (neg2 b31) b25 b27 b21 (neg2 b87) b19 (neg2 b91) b1 (neg2 b101) b576 b444 (neg2 b508) (neg2 b93) b60 (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b275 : ¬ v 275 := u6x1 (d18943 v h) (neg2 b87) b277 b25 b280 b279
  have b323 : ¬ v 323 := u6x1 (d18814 v h) (neg2 b87) b328 b327 b325 b25
  have b443 : v 443 := u9x8 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b382 : ¬ v 382 := u4x0 (d20248 v h) (neg2 b411) (neg2 b443) (neg2 b17)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b39 : ¬ v 39 := u4x1 (d20247 v h) (neg2 b66) (neg2 b508) (neg2 b31)
  exact u3x3 h.g29.c2558 (neg2 b508) (neg2 b65) b39

theorem d21153 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 379 ∨ ¬ v 31 ∨ v 280 ∨ v 25 ∨ ¬ v 87 ∨ ¬ v 5 ∨ ¬ v 91 ∨ v 1 ∨ ¬ v 6 ∨ ¬ v 63 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b14 : v 14 := u11x2 (d21150 v h) b323 (neg2 b379) (neg2 b31) b280 b25 (neg2 b87) (neg2 b91) b1 (neg2 b63) b60
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b277 : v 277 := u6x2 (d18943 v h) (neg2 b87) (neg2 b275) b25 b280 b279
  have b47 : ¬ v 47 := u4x3 h.g5.c472 (neg2 b29) (neg2 b31) (neg2 b45)
  have b82 : v 82 := u2x1 h.g15.c1304 (neg2 b277)
  have b405 : ¬ v 405 := u2x0 h.g24.c2133 b47
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  exact u5x5 (d9724 v h) b59 (neg2 b381) b406 b405 b13

theorem d21154 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 23 ∨ ¬ v 31 ∨ v 607 ∨ v 25 ∨ v 10 ∨ ¬ v 87 ∨ v 19 ∨ ¬ v 5 ∨ ¬ v 138 ∨ ¬ v 91 ∨ v 1 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 576 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 93 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b323 : v 323 := u12x0 (d21153 v h) (neg2 b379) (neg2 b31) b280 b25 (neg2 b87) (neg2 b5) (neg2 b91) b1 (neg2 b6) (neg2 b63) b60
  have b570 : ¬ v 570 := u3x0 h.g34.c2992 (neg2 b323) b1
  have b325 : v 325 := u6x4 (d18814 v h) (neg2 b87) (neg2 b323) b328 b327 b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b311 : v 311 := u5x0 (d10183 v h) b570 b567 b568 (neg2 b91)
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b575 : ¬ v 575 := u2x0 h.g34.c3048 (neg2 b83)
  have b15 : v 15 := u6x0 (d10190 v h) (neg2 b317) b570 b567 b568 (neg2 b91)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  exact u6x6 (d10205 v h) b24 (neg2 b317) b576 b578 b575 (neg2 b93)

theorem d21155 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u8x0 (d21149 v h) (neg2 b6) b20 b444 (neg2 b508) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b136 : ¬ v 136 := u2x1 h.g40.c3566 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b21 : v 21 := u9x0 (d21152 v h) b8 (neg2 b6) b20 b444 (neg2 b508) b58 b60 (neg2 b18)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b153 : v 153 := u7x3 (d18252 v h) (neg2 b92) (neg2 b87) b4 b26 b152 (neg2 b101)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b379 : ¬ v 379 := u20x0 (d21154 v h) b23 (neg2 b31) b607 b25 b10 (neg2 b87) b19 (neg2 b5) (neg2 b138) (neg2 b91) b1 (neg2 b6) (neg2 b101) b576 b444 (neg2 b508) (neg2 b93) b60 (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b275 : ¬ v 275 := u6x1 (d18943 v h) (neg2 b87) b277 b25 b280 b279
  have b281 : ¬ v 281 := u6x0 (d18858 v h) (neg2 b87) b285 b283 b26 b286
  have b323 : ¬ v 323 := u6x1 (d18814 v h) (neg2 b87) b328 b327 b325 b25
  have b329 : ¬ v 329 := u6x2 (d18823 v h) (neg2 b87) b26 b334 b331 b333
  have b411 : v 411 := u10x8 (d20855 v h) (neg2 b87) b334 b286 b26 b333 b285 b331 b283 b60
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b61 : ¬ v 61 := u6x1 (d19465 v h) (neg2 b411) b374 b375 (neg2 b508) b373
  have b380 : ¬ v 380 := u10x1 (d11729 v h) (neg2 b63) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b39 : ¬ v 39 := u4x3 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b443 : v 443 := u20x1 (d20245 v h) b222 (neg2 b508) b20 b571 b575 (neg2 b102) b8 (neg2 b93) b94 (neg2 b2) (neg2 b138) b136 (neg2 b3) (neg2 b17) b444 (neg2 b5) (neg2 b18) (neg2 b6) b10
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  exact u3x3 h.g26.c2297 (neg2 b443) (neg2 b381) b23

theorem d21156 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 443 ∨ v 25 ∨ v 33 ∨ v 35 ∨ v 19 ∨ ¬ v 91 ∨ v 1 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 548 ∨ v 576 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b570 : v 570 := u5x2 (d10480 v h) (neg2 b275) b1 b568 (neg2 b91)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b15 : v 15 := u3x2 h.g34.c2998 (neg2 b570) (neg2 b365)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  exact u8x8 (d18996 v h) b550 (neg2 b287) b19 b548 b578 b576 b547 b575

theorem d21157 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 575 ∨ v 572 ∨ v 25 ∨ v 571 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 576 ∨ v 608 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inl z))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : ¬ v 413 := u3x2 (d9444 v h) (neg2 b70) (neg2 b375)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b414 : v 414 := u4x2 (d10473 v h) (neg2 b70) (neg2 b375) b413
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u11x11 (d16781 v h) (neg2 b317) b575 b571 b574 b578 b576 b572 (neg2 b92) (neg2 b93) (neg2 b17) (neg2 b3)

theorem d21159 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 289 ∨ v 444 ∨ v 10 ∨ ¬ v 173 ∨ v 21 ∨ v 291 ∨ v 339 ∨ ¬ v 102 ∨ v 81 ∨ ¬ v 17 ∨ v 35 ∨ v 337 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b252 : v 252 := u15x8 (d18305 v h) b35 b81 (neg2 b17) b339 b291 (neg2 b173) b21 (neg2 b3) (neg2 b102) b289 b337 b443 b444 b10
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d21160 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 375 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b413 : ¬ v 413 := u3x0 (d10451 v h) (neg2 b443) (neg2 b138)
  have b414 : ¬ v 414 := u3x0 (d10452 v h) (neg2 b443) (neg2 b138)
  have b382 : ¬ v 382 := u4x0 (d20248 v h) (neg2 b411) (neg2 b443) (neg2 b17)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b380 : ¬ v 380 := u10x1 (d11729 v h) (neg2 b63) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  exact u4x4 h.g5.c447 (neg2 b30) (neg2 b32) (neg2 b38) (neg2 b40)

theorem d21161 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u8x0 (d21149 v h) (neg2 b6) b20 b444 (neg2 b508) b58 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b8 : v 8 := u8x0 (d21155 v h) (neg2 b6) b20 b444 (neg2 b508) b58 b60 (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b27 : v 27 := u8x7 (d18756 v h) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b375 : ¬ v 375 := u14x0 (d21157 v h) b575 b572 b25 b571 b4 (neg2 b3) (neg2 b70) (neg2 b17) (neg2 b6) (neg2 b101) b576 b608 (neg2 b93)
  have b443 : ¬ v 443 := u7x0 (d21160 v h) b375 b10 (neg2 b70) (neg2 b17) (neg2 b6) (neg2 b508)
  have b275 : ¬ v 275 := u16x0 (d21156 v h) b443 b25 b33 b35 b19 (neg2 b91) b1 (neg2 b102) (neg2 b101) b548 b576 b444 (neg2 b508) (neg2 b2) (neg2 b18)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u8x8 (d13532 v h) b95 b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247

theorem d21162 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 544 ∨ v 79 ∨ ¬ v 85 ∨ v 187 ∨ v 182 ∨ v 136 ∨ v 6 ∨ v 189 ∨ v 184 ∨ v 444 ∨ v 608 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b26 : v 26 := u7x2 (d21078 v h) b6 b27 b608 b444 b136 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b4 : ¬ v 4 := u9x3 (d20771 v h) b79 (neg2 b26) b27 b184 b189 b187 b182 b6
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  exact u9x9 (d20943 v h) b4 (neg2 b85) b6 b544 b444 b543 b411 b443 b60

theorem d21163 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 27 ∨ v 337 ∨ v 289 ∨ v 79 ∨ v 11 ∨ v 247 ∨ ¬ v 137 ∨ v 17 ∨ v 443 ∨ ¬ v 102 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 93 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b35 : v 35 := u10x0 (d18257 v h) b193 b19 (neg2 b93) (neg2 b102) b79 b289 b337 b443 b444
  exact u4x4 (d19861 v h) (neg2 b64) (neg2 b35) (neg2 b508) (neg2 b27)

theorem d21164 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 11 ∨ v 187 ∨ v 182 ∨ ¬ v 137 ∨ v 17 ∨ v 136 ∨ ¬ v 84 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 102 ∨ v 189 ∨ v 184 ∨ v 179 ∨ v 20 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 93 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b379 : ¬ v 379 := u10x0 (d21139 v h) b11 (neg2 b93) (neg2 b84) b17 b576 b444 (neg2 b63) (neg2 b2) (neg2 b18)
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b27 : v 27 := u13x0 (d21162 v h) b544 b79 (neg2 b85) b187 b182 b136 b6 b189 b184 b444 b608 b60
  have b5 : ¬ v 5 := u17x0 (d21163 v h) (neg2 b27) b337 b289 b79 b11 b247 (neg2 b137) b17 b443 (neg2 b102) b20 b444 (neg2 b508) (neg2 b93) (neg2 b2) (neg2 b18)
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b411 : v 411 := u9x6 (d20943 v h) b4 (neg2 b85) b6 b544 b444 b543 b443 b60
  have b374 : ¬ v 374 := u11x0 (d21138 v h) b539 b11 (neg2 b93) (neg2 b84) b17 b576 b444 b540 (neg2 b2) (neg2 b18)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b61 : ¬ v 61 := u6x1 (d19465 v h) (neg2 b411) b374 b375 (neg2 b508) b373
  exact u2x2 h.g26.c2275 b377 b61

theorem d21165 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b6 : ¬ v 6 := u7x0 (d21161 v h) b20 b444 (neg2 b508) b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b3 : v 3 := u3x1 (d20706 v h) b68 b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b379 : ¬ v 379 := u10x0 (d21139 v h) b11 (neg2 b93) (neg2 b84) b17 b576 b444 (neg2 b63) (neg2 b2) (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b544 : v 544 := u20x0 (d21164 v h) b11 b187 b182 (neg2 b137) b17 b136 (neg2 b84) (neg2 b3) b6 (neg2 b102) b189 b184 b179 b20 b444 (neg2 b508) (neg2 b93) b60 (neg2 b18)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b26 : ¬ v 26 := u4x2 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b30)
  have b5 : v 5 := u11x4 (d15135 v h) (neg2 b22) b373 (neg2 b377) (neg2 b38) b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b27 : v 27 := u7x1 (d21078 v h) b6 b26 b608 b444 b136 b443
  exact u17x17 (d21163 v h) (neg2 b5) (neg2 b27) b337 b289 b79 b11 b247 (neg2 b137) b17 b443 (neg2 b102) b20 b444 (neg2 b508) (neg2 b93) (neg2 b2) (neg2 b18)

theorem d21166 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 94 ∨ ¬ v 39 ∨ ¬ v 31 ∨ ¬ v 21 ∨ v 8 ∨ ¬ v 22 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 20 ∨ v 81 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b138 : v 138 := u8x5 (d19849 v h) b8 (neg2 b5) b94 (neg2 b20) (neg2 b18) (neg2 b6) (neg2 b69)
  have b217 : v 217 := u7x1 (d19850 v h) (neg2 b5) b8 b7 b94 b212 (neg2 b6)
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b10 : ¬ v 10 := u4x0 h.g2.c191 (neg2 b12) (neg2 b21) (neg2 b22)
  have b33 : ¬ v 33 := u4x2 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b39)
  have b252 : v 252 := u5x0 (d18782 v h) b81 b10 b254 b253
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d21167 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 39 ∨ ¬ v 31 ∨ ¬ v 21 ∨ v 98 ∨ ¬ v 69 ∨ ¬ v 20 ∨ ¬ v 29 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d21168 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 22 ∨ v 98 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 20 ∨ ¬ v 508 ∨ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b91 : v 91 := u9x0 (d21167 v h) (neg2 b39) (neg2 b31) (neg2 b21) b98 (neg2 b69) (neg2 b20) (neg2 b29) b58
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b94 : v 94 := u13x1 (d21166 v h) (neg2 b5) (neg2 b39) (neg2 b31) (neg2 b21) b8 (neg2 b22) (neg2 b69) (neg2 b6) b7 (neg2 b20) b81 (neg2 b18)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d21169 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 576 ∨ ¬ v 380 ∨ v 11 ∨ v 17 ∨ v 444 ∨ v 373 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d21170 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 8 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b379 : ¬ v 379 := u10x0 (d21139 v h) b11 (neg2 b93) (neg2 b84) b17 b576 b444 (neg2 b63) (neg2 b2) (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b158 : v 158 := u9x0 (d20017 v h) b7 (neg2 b69) b208 b78 (neg2 b20) b34 b8 b58
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b19 : v 19 := u8x0 (d21169 v h) b576 (neg2 b380) b11 b17 b444 b373 (neg2 b93)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b305 : ¬ v 305 := u5x0 (d18802 v h) b310 b307 (neg2 b92) b12
  have b353 : ¬ v 353 := u5x0 (d18891 v h) (neg2 b92) b358 b12 b355
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  exact u5x5 (d10127 v h) b305 b542 b540 b539 (neg2 b84)

theorem d21171 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : v 576 := u10x0 (d21170 v h) b8 b17 (neg2 b6) (neg2 b20) b444 (neg2 b508) b58 (neg2 b2) (neg2 b18)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b3 : ¬ v 3 := u12x1 (d21168 v h) (neg2 b576) b8 (neg2 b22) b98 (neg2 b69) (neg2 b6) b7 (neg2 b20) (neg2 b508) b58 (neg2 b18)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b138 : v 138 := u3x2 (d20706 v h) b68 b3
  have b91 : v 91 := u9x0 (d21167 v h) (neg2 b39) (neg2 b31) (neg2 b21) b98 (neg2 b69) (neg2 b20) (neg2 b29) b58
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u13x13 (d21166 v h) (neg2 b5) b94 (neg2 b39) (neg2 b31) (neg2 b21) b8 (neg2 b22) (neg2 b69) (neg2 b6) b7 (neg2 b20) b81 (neg2 b18)

theorem d21172 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b8 : v 8 := u9x0 (d21171 v h) b17 (neg2 b6) (neg2 b20) b444 (neg2 b508) b58 (neg2 b2) (neg2 b18)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b576 : v 576 := u8x1 (d21169 v h) b19 (neg2 b380) b11 b17 b444 b373 (neg2 b93)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b249 : v 249 := u5x0 (d18775 v h) b9 b247 b248 b81
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b91 : v 91 := u9x0 (d21167 v h) (neg2 b39) (neg2 b31) (neg2 b21) b98 (neg2 b69) (neg2 b20) (neg2 b29) b58
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d21173 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 443 ∨ ¬ v 379 ∨ v 576 ∨ ¬ v 87 ∨ ¬ v 101 ∨ v 572 ∨ v 291 ∨ v 339 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 34 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 93 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b26 : v 26 := u18x6 (d20254 v h) (neg2 b508) b576 (neg2 b87) b568 b373 b34 b27 b572 b291 b339 b4 (neg2 b3) (neg2 b70) (neg2 b17) b444 (neg2 b5) (neg2 b6)
  have b79 : ¬ v 79 := u9x0 (d20888 v h) (neg2 b87) b27 b291 b339 b19 (neg2 b101) b444 b443
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b413 : v 413 := u20x1 (d20253 v h) b443 b612 b576 (neg2 b87) b34 b60 b27 (neg2 b101) b572 (neg2 b102) b291 b339 (neg2 b93) b19 b4 (neg2 b138) (neg2 b3) (neg2 b17) b444
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b323 : v 323 := u12x0 (d21153 v h) (neg2 b379) (neg2 b31) b280 b25 (neg2 b87) (neg2 b5) (neg2 b91) b1 (neg2 b6) (neg2 b63) b60
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  exact u3x3 h.g39.c3453 (neg2 b614) (neg2 b323) b33

theorem d21174 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 21 ∨ v 576 ∨ ¬ v 87 ∨ ¬ v 101 ∨ v 572 ∨ v 291 ∨ v 339 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 34 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 93 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b414 : ¬ v 414 := u16x0 (d13700 v h) b443 (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b572 b444 b576 b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b27 : v 27 := u20x0 (d21173 v h) b443 (neg2 b379) b576 (neg2 b87) (neg2 b101) b572 b291 b339 (neg2 b3) (neg2 b70) b33 (neg2 b17) (neg2 b6) b34 b444 (neg2 b508) (neg2 b93) b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b413 : ¬ v 413 := u13x0 (d20252 v h) b612 (neg2 b87) b568 b373 b34 b26 b572 b4 b1 (neg2 b70) (neg2 b5) (neg2 b6)
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d21175 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 337 ∨ v 331 ∨ v 289 ∨ v 283 ∨ v 21 ∨ v 334 ∨ v 286 ∨ ¬ v 87 ∨ ¬ v 101 ∨ ¬ v 102 ∨ v 333 ∨ v 285 ∨ v 291 ∨ v 339 ∨ ¬ v 5 ∨ ¬ v 3 ∨ v 587 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 173 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b27 : v 27 := u9x5 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b337 (neg2 b101) b443
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b35 : v 35 := u14x11 (d21159 v h) b443 b289 b444 b10 (neg2 b173) b21 b291 b339 (neg2 b102) b81 (neg2 b17) b337 (neg2 b3)
  have b281 : ¬ v 281 := u6x0 (d18858 v h) (neg2 b87) b285 b283 b26 b286
  have b329 : ¬ v 329 := u6x2 (d18823 v h) (neg2 b87) b26 b334 b331 b333
  have b31 : v 31 := u10x5 (d18260 v h) b333 (neg2 b87) b608 b283 b331 b26 b152 (neg2 b101) b587
  have b65 : ¬ v 65 := u4x0 (d19862 v h) (neg2 b35) (neg2 b508) (neg2 b27)
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  exact u5x5 (d9920 v h) b60 (neg2 b381) b438 b14 b437

theorem d21176 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 576 ∨ ¬ v 87 ∨ ¬ v 101 ∨ v 572 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 34 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 173 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b587 : ¬ v 587 := u4x0 (d11530 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b379 : ¬ v 379 := u19x0 (d21174 v h) b21 b576 (neg2 b87) (neg2 b101) b572 b291 b339 (neg2 b3) (neg2 b70) b33 (neg2 b17) (neg2 b6) b34 b444 (neg2 b508) (neg2 b93) b60 (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b443 : v 443 := u25x0 (d21175 v h) b337 b331 b289 b283 b21 b334 b286 (neg2 b87) (neg2 b101) (neg2 b102) b333 b285 b291 b339 (neg2 b5) (neg2 b3) b587 (neg2 b17) (neg2 b6) b444 (neg2 b508) (neg2 b173) (neg2 b2) b60
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b382 : ¬ v 382 := u4x0 (d20248 v h) (neg2 b411) (neg2 b443) (neg2 b17)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b39 : ¬ v 39 := u4x1 (d20247 v h) (neg2 b66) (neg2 b508) (neg2 b31)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  exact u3x3 h.g29.c2558 (neg2 b508) (neg2 b65) b39

theorem d21177 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 87 ∨ ¬ v 101 ∨ v 572 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 34 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 173 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u16x0 (d21176 v h) b576 (neg2 b87) (neg2 b101) b572 (neg2 b3) (neg2 b70) b33 (neg2 b17) (neg2 b6) b34 b444 (neg2 b508) (neg2 b173) b60 (neg2 b18)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b27 : v 27 := u18x7 (d20254 v h) (neg2 b508) b576 (neg2 b87) b568 b373 b34 b26 b572 b291 b339 b4 (neg2 b3) (neg2 b70) (neg2 b17) b444 (neg2 b5) (neg2 b6)
  have b153 : v 153 := u7x3 (d18252 v h) (neg2 b92) (neg2 b87) b4 b26 b152 (neg2 b101)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b379 : ¬ v 379 := u20x0 (d21154 v h) b23 (neg2 b31) b607 b25 b10 (neg2 b87) b19 (neg2 b5) (neg2 b138) (neg2 b91) b1 (neg2 b6) (neg2 b101) b576 b444 (neg2 b508) (neg2 b93) b60 (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b323 : ¬ v 323 := u6x1 (d18814 v h) (neg2 b87) b328 b327 b325 b25
  have b411 : v 411 := u9x7 (d20887 v h) b26 (neg2 b87) b333 b285 (neg2 b101) b331 b283 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b443 : ¬ v 443 := u7x0 (d21160 v h) b375 b10 (neg2 b70) (neg2 b17) (neg2 b6) (neg2 b508)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b88 : v 88 := u10x0 (d16379 v h) (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b35 : ¬ v 35 := u4x1 (d19862 v h) (neg2 b65) (neg2 b508) (neg2 b27)
  exact u9x9 (d18751 v h) (neg2 b88) b35 b443 b444 (neg2 b102) b339 b291 b289 b337

theorem d21178 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 25 ∨ ¬ v 31 ∨ ¬ v 21 ∨ ¬ v 87 ∨ ¬ v 5 ∨ ¬ v 91 ∨ v 59 ∨ v 33 ∨ v 1 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 20 ∨ ¬ v 63 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b378 : ¬ v 378 := u10x1 (d14595 v h) (neg2 b379) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)
  have b323 : v 323 := u12x0 (d21153 v h) (neg2 b379) (neg2 b31) b280 b25 (neg2 b87) (neg2 b5) (neg2 b91) b1 (neg2 b6) (neg2 b63) b60
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b325 : v 325 := u6x4 (d18814 v h) (neg2 b87) (neg2 b323) b328 b327 b25
  exact u2x2 h.g19.c1676 (neg2 b325) b83

theorem d21179 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u6x0 (d21165 v h) b444 (neg2 b508) b58 b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : v 17 := u8x0 (d21172 v h) (neg2 b6) (neg2 b20) b444 (neg2 b508) b58 (neg2 b2) (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b8 : ¬ v 8 := u3x1 (d16358 v h) (neg2 b70) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b576 : v 576 := u15x0 (d21177 v h) (neg2 b87) (neg2 b101) b572 (neg2 b3) (neg2 b70) b33 (neg2 b17) (neg2 b6) b34 b444 (neg2 b508) (neg2 b173) b60 (neg2 b18)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b66 : ¬ v 66 := u4x0 (d20247 v h) (neg2 b39) (neg2 b508) (neg2 b31)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b379 : ¬ v 379 := u15x0 (d21178 v h) b25 (neg2 b31) (neg2 b21) (neg2 b87) (neg2 b5) (neg2 b91) b59 b33 b1 (neg2 b6) b7 (neg2 b20) (neg2 b63) b60
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b275 : ¬ v 275 := u6x1 (d18943 v h) (neg2 b87) b277 b25 b280 b279
  have b323 : ¬ v 323 := u6x1 (d18814 v h) (neg2 b87) b328 b327 b325 b25
  have b411 : v 411 := u9x7 (d20887 v h) b26 (neg2 b87) b333 b285 (neg2 b101) b331 b283 b60
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b16 : v 16 := u3x2 h.g24.c2172 (neg2 b411) (neg2 b382)
  have b15 : v 15 := u5x0 (d10308 v h) (neg2 b382) b374 b375 b373
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d21180 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u6x0 (d21165 v h) b444 (neg2 b508) b58 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b6 : ¬ v 6 := u6x0 (d21179 v h) b444 (neg2 b508) b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b3 : v 3 := u3x1 (d20706 v h) b68 b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b64 : ¬ v 64 := u3x1 h.g29.c2557 (neg2 b508) b38
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b576 : v 576 := u10x5 (d21139 v h) (neg2 b379) b11 (neg2 b93) (neg2 b84) b17 b444 (neg2 b63) (neg2 b2) (neg2 b18)
  have b4 : v 4 := u9x0 (d20943 v h) (neg2 b85) b6 b544 b444 b543 b411 b443 b60
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b275 : v 275 := u9x0 (d14566 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b7 (neg2 b21) b59 (neg2 b20)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b91 : v 91 := u9x0 (d21167 v h) (neg2 b39) (neg2 b31) (neg2 b21) b98 (neg2 b69) (neg2 b20) (neg2 b29) b58
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b570 : v 570 := u5x2 (d10480 v h) (neg2 b275) b1 b568 (neg2 b91)
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  exact u2x2 h.g34.c2991 (neg2 b570) b359

theorem d21182 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 378 ∨ ¬ v 85 ∨ v 321 ∨ v 369 ∨ v 91 ∨ v 33 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 27 ∨ v 612 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b16 : v 16 := u8x0 (d17998 v h) b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)
  have b119 : v 119 := u8x2 (d19575 v h) (neg2 b35) b25 b33 b91 b124 (neg2 b27) b58
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  exact u2x2 h.g8.c683 (neg2 b119) b32

theorem d21183 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 137 ∨ ¬ v 13 ∨ ¬ v 98 ∨ v 267 ∨ v 252 ∨ v 33 ∨ v 25 ∨ ¬ v 84 ∨ v 59 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 612 ∨ v 81 ∨ ¬ v 63 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b208 : v 208 := u4x2 (d18966 v h) (neg2 b98) b7 b207
  have b243 : v 243 := u3x2 (d18846 v h) (neg2 b98) b9
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b369 : ¬ v 369 := u4x0 (d19848 v h) (neg2 b95) (neg2 b20) (neg2 b93)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b596 : ¬ v 596 := u3x0 h.g37.c3277 (neg2 b63) b9
  have b595 : ¬ v 595 := u3x0 h.g37.c3268 (neg2 b379) b9
  have b378 : ¬ v 378 := u10x1 (d14595 v h) (neg2 b379) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b102 : ¬ v 102 := u13x0 (d21182 v h) b378 (neg2 b85) b321 b369 b91 b33 b25 (neg2 b6) (neg2 b35) (neg2 b27) b612 b58
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b42 : ¬ v 42 := u8x0 (d19124 v h) (neg2 b2) (neg2 b18) (neg2 b13) b81 (neg2 b21) b267 b269
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b365 : ¬ v 365 := u7x0 (d19844 v h) b369 (neg2 b84) b367 (neg2 b13) (neg2 b85) (neg2 b14)
  have b317 : ¬ v 317 := u4x1 (d18885 v h) b89 b319 b321
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  exact u5x5 (d10239 v h) b317 (neg2 b98) b595 b596 b598

theorem d21184 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 367 ∨ v 319 ∨ ¬ v 85 ∨ v 321 ∨ v 369 ∨ v 91 ∨ v 33 ∨ v 25 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 27 ∨ v 612 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b16 : v 16 := u8x0 (d17998 v h) b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)
  have b119 : v 119 := u8x2 (d19575 v h) (neg2 b35) b25 b33 b91 b124 (neg2 b27) b58
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  exact u2x2 h.g8.c683 (neg2 b119) b32

theorem d21185 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 444 ∨ v 612 ∨ v 81 ∨ ¬ v 63 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b596 : ¬ v 596 := u3x0 h.g37.c3277 (neg2 b63) b9
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b123 : ¬ v 123 := u8x0 (d19685 v h) b252 (neg2 b69) (neg2 b6) (neg2 b27) b81 b10 (neg2 b29)
  have b98 : v 98 := u6x0 (d20000 v h) b33 (neg2 b20) b58 b123 (neg2 b69)
  have b13 : v 13 := u5x1 (d19561 v h) (neg2 b98) b79 (neg2 b35) (neg2 b84)
  have b208 : v 208 := u4x2 (d18966 v h) (neg2 b98) b7 b207
  have b243 : v 243 := u3x2 (d18846 v h) (neg2 b98) b9
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b96 : ¬ v 96 := u5x0 (d11647 v h) (neg2 b208) (neg2 b243) (neg2 b20) (neg2 b21)
  have b369 : ¬ v 369 := u4x0 (d19848 v h) (neg2 b95) (neg2 b20) (neg2 b93)
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b379 : ¬ v 379 := u21x0 (d21183 v h) (neg2 b137) (neg2 b13) (neg2 b98) b267 b252 b33 b25 (neg2 b84) b59 (neg2 b6) (neg2 b35) (neg2 b27) (neg2 b21) (neg2 b20) b612 b81 (neg2 b63) b58 (neg2 b2) (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b102 : ¬ v 102 := u14x0 (d21184 v h) b367 b319 (neg2 b85) b321 b369 b91 b33 b25 (neg2 b6) (neg2 b35) (neg2 b27) b612 b58
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b253 : v 253 := u5x4 (d18782 v h) b252 b81 b10 b254
  have b42 : ¬ v 42 := u8x0 (d19124 v h) (neg2 b2) (neg2 b18) (neg2 b13) b81 (neg2 b21) b267 b269
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b365 : ¬ v 365 := u7x0 (d19844 v h) b369 (neg2 b84) b367 (neg2 b13) (neg2 b85) (neg2 b14)
  have b317 : ¬ v 317 := u4x1 (d18885 v h) b89 b319 b321
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  exact u5x5 (d10239 v h) b317 (neg2 b98) b595 b596 b598

theorem d21186 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 444 ∨ ¬ v 508 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  exact u6x6 (d19465 v h) (neg2 b411) (neg2 b61) b374 b375 (neg2 b508) b373

theorem d21187 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 59 ∨ ¬ v 69 ∨ v 7 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 508 ∨ ¬ v 376 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b275 : v 275 := u9x0 (d14566 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b7 (neg2 b21) b59 (neg2 b20)
  have b323 : ¬ v 323 := u4x2 (d16972 v h) (neg2 b275) (neg2 b508) (neg2 b69)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  exact u10x10 (d17598 v h) (neg2 b379) (neg2 b18) b394 b386 b398 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)

theorem d21188 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 78 ∨ v 92 ∨ v 34 ∨ ¬ v 35 ∨ v 26 ∨ ¬ v 61 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  exact u9x9 (d14405 v h) b78 b159 b154 b34 (neg2 b35) b26 (neg2 b27) (neg2 b61) b92

theorem d21189 (v : Nat → Prop) (h : Inputs v) : v 159 ∨ v 78 ∨ v 92 ∨ v 17 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 27 ∨ v 26 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 29 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : ¬ v 159 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b154 : v 154 := u8x5 (d19602 v h) b26 b92 b78 b34 b159 (neg2 b27) (neg2 b35)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  exact u5x5 (d18880 v h) b112 b114 b113 b58 b17

theorem d21190 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b444 : v 444 := u5x0 (d21180 v h) (neg2 b508) b58 b60 (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b26 : ¬ v 26 := u4x0 (d19060 v h) (neg2 b63) (neg2 b444) (neg2 b18)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b70 : ¬ v 70 := u4x0 (d21186 v h) (neg2 b444) (neg2 b508) b60
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b6 : ¬ v 6 := u10x1 (d21185 v h) b17 (neg2 b35) (neg2 b444) b612 b81 (neg2 b63) b58 (neg2 b2) (neg2 b18)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b78 : ¬ v 78 := u9x0 (d21187 v h) b59 (neg2 b69) b7 (neg2 b21) (neg2 b20) (neg2 b508) (neg2 b376) (neg2 b18)
  have b159 : v 159 := u12x0 (d21189 v h) b78 b92 b17 b34 (neg2 b35) (neg2 b27) b26 (neg2 b21) (neg2 b20) (neg2 b29) b58
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b24 : ¬ v 24 := u3x0 (d18666 v h) (neg2 b40) (neg2 b20)
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d21191 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 94 ∨ ¬ v 3 ∨ ¬ v 379 ∨ v 5 ∨ ¬ v 19 ∨ v 21 ∨ ¬ v 69 ∨ v 443 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b8 : v 8 := u6x1 (d20394 v h) b87 b94 (neg2 b19) b20 (neg2 b6)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b375 : ¬ v 375 := u7x0 (d15166 v h) b35 b5 b443 b508 b444 b33
  have b374 : ¬ v 374 := u7x0 (d15167 v h) b5 b21 b443 b508 b444 b33
  exact u5x5 (d10306 v h) b9 (neg2 b379) b374 b375 b373

theorem d21192 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 38 ∨ v 608 ∨ v 95 ∨ v 35 ∨ ¬ v 8 ∨ ¬ v 85 ∨ v 10 ∨ v 607 ∨ ¬ v 377 ∨ v 252 ∨ v 5 ∨ v 192 ∨ v 247 ∨ v 177 ∨ ¬ v 22 ∨ v 443 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 194 ∨ v 179 ∨ v 444 ∨ v 508 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b81 : v 81 := u8x1 (d18761 v h) (neg2 b7) b247 b252 b9 b95 b10 (neg2 b8)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b193 : v 193 := u5x1 (d18907 v h) (neg2 b81) b35 b192 b194
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b24 : ¬ v 24 := u4x1 h.g4.c363 (neg2 b22) (neg2 b38) (neg2 b40)
  have b16 : ¬ v 16 := u3x0 (d18728 v h) (neg2 b8) (neg2 b40)
  have b13 : ¬ v 13 := u3x1 (d18679 v h) (neg2 b7) (neg2 b39)
  have b79 : ¬ v 79 := u8x2 (d17992 v h) b24 b16 b608 (neg2 b101) (neg2 b93) (neg2 b85) b607
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  exact u5x5 (d18901 v h) b178 b179 b5 b177 b79

theorem d21193 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b3 : v 3 := u5x3 (d18945 v h) b109 b107 b108 b58
  have b27 : ¬ v 27 := u8x0 (d20346 v h) (neg2 b22) (neg2 b19) b118 b119 (neg2 b3) b58 (neg2 b6)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b607 : ¬ v 607 := u3x0 h.g38.c3389 (neg2 b377) b27
  have b25 : v 25 := u13x0 (d21191 v h) b94 (neg2 b3) (neg2 b379) b5 (neg2 b19) b21 (neg2 b69) b443 (neg2 b6) b20 b444 b508
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b138 : ¬ v 138 := u9x5 (d20821 v h) b10 b576 b508 b21 b444 (neg2 b69) b443 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b8 : v 8 := u8x6 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b25)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b375 : ¬ v 375 := u7x0 (d15166 v h) b35 b5 b443 b508 b444 b33
  have b122 : v 122 := u5x0 (d18974 v h) b33 b124 b58 b123
  have b374 : ¬ v 374 := u7x0 (d15167 v h) b5 b21 b443 b508 b444 b33
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b373 : v 373 := u5x4 (d10306 v h) b9 (neg2 b379) b374 b375
  have b7 : ¬ v 7 := u24x0 (d21192 v h) (neg2 b38) b608 b95 b35 (neg2 b8) (neg2 b85) b10 b607 (neg2 b377) b252 b5 b192 b247 b177 (neg2 b22) b443 (neg2 b102) (neg2 b101) b194 b179 b444 b508 (neg2 b93)
  exact u2x2 (d18693 v h) (neg2 b373) b7

theorem d21194 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 380 ∨ v 152 ∨ v 26 ∨ ¬ v 21 ∨ v 11 ∨ v 304 ∨ v 352 ∨ ¬ v 84 ∨ v 17 ∨ ¬ v 6 ∨ v 154 ∨ v 507 ∨ v 576 ∨ v 444 ∨ v 508 ∨ ¬ v 93 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b379 : ¬ v 379 := u10x0 (d21139 v h) b11 (neg2 b93) (neg2 b84) b17 b576 b444 (neg2 b63) (neg2 b2) (neg2 b18)
  have b19 : v 19 := u8x0 (d21169 v h) b576 (neg2 b380) b11 b17 b444 b373 (neg2 b93)
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b10 : ¬ v 10 := u4x1 h.g2.c183 (neg2 b6) (neg2 b19) (neg2 b21)
  have b153 : v 153 := u5x4 (d18841 v h) b26 b78 b154 b152
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  exact u9x9 (d19778 v h) (neg2 b84) b304 b351 b303 (neg2 b63) b508 b9 b507 b352

theorem d21195 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 35 ∨ v 34 ∨ ¬ v 377 ∨ v 63 ∨ v 540 ∨ ¬ v 84 ∨ ¬ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b299 : ¬ v 299 := u6x2 (d11689 v h) b9 (neg2 b347) b540 b539 (neg2 b84)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  exact u9x9 (d16060 v h) b63 (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)

theorem d21196 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 248 ∨ v 108 ∨ v 291 ∨ v 339 ∨ ¬ v 7 ∨ v 27 ∨ v 374 ∨ v 63 ∨ v 607 ∨ ¬ v 21 ∨ ¬ v 22 ∨ v 86 ∨ ¬ v 69 ∨ v 443 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 508 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b5 : ¬ v 5 := u9x0 (d21195 v h) b35 b34 (neg2 b377) b63 b540 (neg2 b84) (neg2 b2) (neg2 b376)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b81 : ¬ v 81 := u9x0 (d19846 v h) b35 b444 b443 b291 b5 b339 (neg2 b102) (neg2 b84)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b249 : v 249 := u5x0 (d18775 v h) b9 b247 b248 b81
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b33 : ¬ v 33 := u21x1 (d20831 v h) b27 b35 b20 b607 b30 (neg2 b25) (neg2 b101) b444 (neg2 b22) b109 (neg2 b102) b218 b108 b291 b339 (neg2 b6) (neg2 b93) b86 b58 b443
  have b40 : ¬ v 40 := u3x1 (d18664 v h) (neg2 b7) (neg2 b15)
  have b375 : ¬ v 375 := u7x0 (d15166 v h) b35 b5 b443 b508 b444 b33
  have b59 : ¬ v 59 := u8x0 (d14230 v h) b40 (neg2 b377) b444 b443 (neg2 b102) b35 b33
  have b373 : v 373 := u5x4 (d10306 v h) b9 (neg2 b379) b374 b375
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d21197 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 3 ∨ v 34 ∨ ¬ v 7 ∨ ¬ v 379 ∨ ¬ v 21 ∨ v 11 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 508 ∨ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b122 : v 122 := u5x0 (d18974 v h) b33 b124 b58 b123
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b37 : ¬ v 37 := u4x2 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b38)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b373 : v 373 := u8x6 (d21169 v h) b19 b576 (neg2 b380) b11 b17 b444 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  exact u2x2 h.g23.c2047 (neg2 b373) b59

theorem d21198 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 35 ∨ ¬ v 7 ∨ v 27 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b21 : v 21 := u8x0 (d21193 v h) b17 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b63 : ¬ v 63 := u19x0 (d21194 v h) (neg2 b380) b152 b26 (neg2 b21) b11 b304 b352 (neg2 b84) b17 (neg2 b6) b154 b507 b576 b444 b508 (neg2 b93) (neg2 b2) (neg2 b18)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b5 : ¬ v 5 := u9x0 (d21195 v h) b35 b34 (neg2 b377) b63 b540 (neg2 b84) (neg2 b2) (neg2 b376)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b374 : ¬ v 374 := u11x0 (d21138 v h) b539 b11 (neg2 b93) (neg2 b84) b17 b576 b444 b540 (neg2 b2) (neg2 b18)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  exact u22x22 (d21196 v h) b35 b248 b108 b291 b339 (neg2 b7) b27 b374 b63 b607 (neg2 b21) (neg2 b22) b86 (neg2 b69) b443 (neg2 b6) b20 b444 b508 b58 (neg2 b2) (neg2 b376)

theorem d21199 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 7 ∨ v 27 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b21 : v 21 := u8x0 (d21193 v h) b17 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b63 : ¬ v 63 := u19x0 (d21194 v h) (neg2 b380) b152 b26 (neg2 b21) b11 b304 b352 (neg2 b84) b17 (neg2 b6) b154 b507 b576 b444 b508 (neg2 b93) (neg2 b2) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b35 : ¬ v 35 := u14x0 (d21197 v h) (neg2 b3) b34 (neg2 b7) (neg2 b379) (neg2 b21) b11 b17 (neg2 b6) b20 b444 b508 b58 b60
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b5 : ¬ v 5 := u9x0 (d21195 v h) b35 b34 (neg2 b377) b63 b540 (neg2 b84) (neg2 b2) (neg2 b376)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b138 : ¬ v 138 := u11x0 (d21198 v h) b35 (neg2 b7) b27 b17 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b81 : v 81 := u7x6 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b248 b247 (neg2 b24)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d21200 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 27 ∨ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b21 : v 21 := u8x0 (d21193 v h) b17 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b3 : ¬ v 3 := u10x0 (d21199 v h) (neg2 b7) b27 b17 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b138 : v 138 := u3x2 (d20706 v h) b68 b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b35 : v 35 := u11x1 (d21198 v h) (neg2 b138) (neg2 b7) b27 b17 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b107 : v 107 := u5x1 (d18945 v h) b109 b108 b3 b58
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b10 : ¬ v 10 := u4x0 h.g2.c191 (neg2 b12) (neg2 b21) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b25 : v 25 := u7x3 (d19573 v h) b98 (neg2 b21) b118 (neg2 b29) b58 (neg2 b69)
  have b79 : ¬ v 79 := u10x1 (d19779 v h) b292 b19 (neg2 b84) b339 b5 b444 b443 b291 b340
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b78 : ¬ v 78 := u9x0 (d20838 v h) b351 b303 b10 b508 b304 b352 b507 (neg2 b84)
  have b33 : v 33 := u5x1 (d18974 v h) b122 b124 b58 b123
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b39 : ¬ v 39 := u4x3 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33)
  exact u2x2 h.g9.c832 (neg2 b158) b39

theorem d21201 (v : Nat → Prop) (h : Inputs v) : v 373 ∨ v 374 ∨ ¬ v 379 ∨ v 540 ∨ ¬ v 380 ∨ v 11 ∨ ¬ v 84 ∨ v 17 ∨ v 576 ∨ v 444 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : ¬ v 373 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : v 19 := u8x0 (d21169 v h) b576 (neg2 b380) b11 b17 b444 b373 (neg2 b93)
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b311 : ¬ v 311 := u7x0 (d11388 v h) (neg2 b445) b539 b540 b542 (neg2 b84) (neg2 b19)
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d21202 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b21 : v 21 := u8x0 (d21193 v h) b17 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b63 : ¬ v 63 := u19x0 (d21194 v h) (neg2 b380) b152 b26 (neg2 b21) b11 b304 b352 (neg2 b84) b17 (neg2 b6) b154 b507 b576 b444 b508 (neg2 b93) (neg2 b2) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b374 : ¬ v 374 := u11x0 (d21138 v h) b539 b11 (neg2 b93) (neg2 b84) b17 b576 b444 b540 (neg2 b2) (neg2 b18)
  have b373 : v 373 := u11x0 (d21201 v h) b374 (neg2 b379) b540 (neg2 b380) b11 (neg2 b84) b17 b576 b444 (neg2 b93)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b7 : v 7 := u2x1 (d18693 v h) (neg2 b373)
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b339 : ¬ v 339 := u5x3 (d11808 v h) b58 b98 (neg2 b6) (neg2 b59)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b27 : v 27 := u9x1 (d21200 v h) (neg2 b7) b17 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b138 : v 138 := u3x2 (d20706 v h) b68 b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b377 : v 377 := u3x0 (d11995 v h) b10 (neg2 b59)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b78 : ¬ v 78 := u9x0 (d20838 v h) b351 b303 b10 b508 b304 b352 b507 (neg2 b84)
  have b35 : ¬ v 35 := u9x7 (d19603 v h) b26 b78 b157 b159 b154 (neg2 b27) b34 b152
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b5 : ¬ v 5 := u9x0 (d21195 v h) b35 b34 (neg2 b377) b63 b540 (neg2 b84) (neg2 b2) (neg2 b376)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b79 : ¬ v 79 := u10x1 (d19779 v h) b292 b19 (neg2 b84) b339 b5 b444 b443 b291 b340
  have b13 : ¬ v 13 := u3x1 (d18679 v h) (neg2 b7) (neg2 b39)
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d21204 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 65 ∨ ¬ v 31 ∨ v 81 ∨ v 79 ∨ v 301 ∨ v 349 ∨ v 303 ∨ v 351 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 20 ∨ v 508 ∨ ¬ v 173 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : v 88 := u10x0 (d16379 v h) (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u10x10 (d18752 v h) (neg2 b88) b301 b349 b507 b303 b351 b352 b304 b508 b37

theorem d21205 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 361 ∨ v 337 ∨ v 313 ∨ v 289 ∨ v 81 ∨ v 79 ∨ v 78 ∨ v 373 ∨ v 301 ∨ v 349 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b17 : v 17 := u7x0 (d21202 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b8 : ¬ v 8 := u8x0 (d18756 v h) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b443 : v 443 := u9x8 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101)
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b35 : v 35 := u18x0 (d21204 v h) (neg2 b65) (neg2 b31) b81 b79 b301 b349 b303 b351 (neg2 b5) (neg2 b3) (neg2 b17) (neg2 b6) b20 b508 (neg2 b173) (neg2 b2) (neg2 b18)
  have b34 : ¬ v 34 := u4x0 (d10460 v h) (neg2 b138) (neg2 b91) (neg2 b35)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b88 : v 88 := u10x0 (d16379 v h) (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u10x10 (d18752 v h) (neg2 b88) b301 b349 b507 b303 b351 b352 b304 b508 b37

theorem d21206 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 63 ∨ v 21 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b17 : v 17 := u7x0 (d21202 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b379 : ¬ v 379 := u7x0 (d16378 v h) (neg2 b63) b19 (neg2 b93) b507 b21 b508
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b27 : v 27 := u17x0 (d21205 v h) b361 b337 b313 b289 b81 b79 b78 b373 b301 b349 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : v 443 := u14x0 (d21159 v h) b289 b444 b10 (neg2 b173) b21 b291 b339 (neg2 b102) b81 (neg2 b17) b35 b337 (neg2 b3)
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  exact u18x18 (d21204 v h) b35 (neg2 b65) (neg2 b31) b81 b79 b301 b349 b303 b351 (neg2 b5) (neg2 b3) (neg2 b17) (neg2 b6) b20 b508 (neg2 b173) (neg2 b2) (neg2 b18)

theorem d21207 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 21 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : v 17 := u7x0 (d21202 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b379 : ¬ v 379 := u7x0 (d16378 v h) (neg2 b63) b19 (neg2 b93) b507 b21 b508
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b27 : v 27 := u17x0 (d21205 v h) b361 b337 b313 b289 b81 b79 b78 b373 b301 b349 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b35 : v 35 := u9x0 (d21206 v h) (neg2 b63) b21 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 (d10460 v h) (neg2 b138) (neg2 b91) (neg2 b35)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b85 : ¬ v 85 := u10x0 (d19270 v h) b351 b507 b303 b301 b349 b508 b352 b304 b10
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  exact u9x9 (d19603 v h) b26 b78 b157 b159 b154 (neg2 b27) b34 (neg2 b35) b152

theorem d21208 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u7x0 (d21202 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b63 : ¬ v 63 := u8x0 (d21207 v h) b21 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  exact u9x9 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507 (neg2 b93)

theorem d21209 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 63 ∨ v 373 ∨ v 10 ∨ ¬ v 92 ∨ v 4 ∨ ¬ v 91 ∨ v 1 ∨ v 507 ∨ v 508 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b570 : v 570 := u6x2 (d10186 v h) b9 (neg2 b299) b567 b568 (neg2 b91)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  exact u3x3 h.g34.c2992 (neg2 b570) (neg2 b323) b1

theorem d21211 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 27 ∨ v 367 ∨ v 319 ∨ v 81 ∨ v 10 ∨ ¬ v 21 ∨ v 253 ∨ v 248 ∨ ¬ v 6 ∨ ¬ v 102 ∨ v 20 ∨ ¬ v 93 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b24 : ¬ v 24 := u7x5 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b248 b247 b81
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b32 : v 32 := u7x3 (d18035 v h) b24 b319 b367 b20 (neg2 b102) (neg2 b93)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27) (neg2 b32)

theorem d21212 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 63 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b17 : v 17 := u7x0 (d21202 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b21 : v 21 := u7x0 (d21208 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : ¬ v 379 := u11x0 (d21209 v h) (neg2 b63) b373 b10 (neg2 b92) b4 (neg2 b91) b1 b507 b508 b60
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b27 : v 27 := u17x0 (d21205 v h) b361 b337 b313 b289 b81 b79 b78 b373 b301 b349 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b88 : v 88 := u15x0 (d21211 v h) (neg2 b27) b367 b319 b81 b10 (neg2 b21) b253 b248 (neg2 b6) (neg2 b102) b20 (neg2 b93) (neg2 b2) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : v 443 := u9x2 (d18751 v h) (neg2 b88) b35 b444 (neg2 b102) b339 b291 b289 b337
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  exact u18x18 (d21204 v h) b35 (neg2 b65) (neg2 b31) b81 b79 b301 b349 b303 b351 (neg2 b5) (neg2 b3) (neg2 b17) (neg2 b6) b20 b508 (neg2 b173) (neg2 b2) (neg2 b18)

theorem d21213 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b17 : v 17 := u7x0 (d21202 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b21 : v 21 := u7x0 (d21208 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b379 : ¬ v 379 := u11x0 (d21209 v h) (neg2 b63) b373 b10 (neg2 b92) b4 (neg2 b91) b1 b507 b508 b60
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b27 : v 27 := u17x0 (d21205 v h) b361 b337 b313 b289 b81 b79 b78 b373 b301 b349 (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b88 : v 88 := u15x0 (d21211 v h) (neg2 b27) b367 b319 b81 b10 (neg2 b21) b253 b248 (neg2 b6) (neg2 b102) b20 (neg2 b93) (neg2 b2) (neg2 b18)
  have b35 : v 35 := u8x0 (d21212 v h) (neg2 b63) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u10x10 (d18752 v h) (neg2 b88) b301 b349 b507 b303 b351 b352 b304 b508 b37

theorem d21214 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 35 ∨ v 443 ∨ v 411 ∨ v 26 ∨ ¬ v 21 ∨ ¬ v 92 ∨ v 94 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 507 ∨ v 20 ∨ v 444 ∨ v 508 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b153 : v 153 := u7x3 (d18252 v h) (neg2 b92) (neg2 b87) b4 b26 b152 (neg2 b101)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  exact u2x2 h.g34.c3032 (neg2 b574) b359

theorem d21215 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 81 ∨ ¬ v 27 ∨ v 35 ∨ v 443 ∨ v 10 ∨ ¬ v 21 ∨ v 253 ∨ v 291 ∨ v 339 ∨ v 248 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 102 ∨ v 20 ∨ v 444 ∨ ¬ v 93 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b24 : ¬ v 24 := u7x5 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b248 b247 b81
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b32 : v 32 := u6x1 (d18547 v h) b24 (neg2 b79) (neg2 b93) (neg2 b102) b20
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27) (neg2 b32)

theorem d21216 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 568 ∨ v 33 ∨ ¬ v 91 ∨ v 1 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b570 : ¬ v 570 := u3x0 h.g34.c2992 (neg2 b323) b1
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : ¬ v 299 := u6x1 (d10186 v h) b9 b570 b567 b568 (neg2 b91)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d21217 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 379 ∨ v 373 ∨ ¬ v 5 ∨ ¬ v 91 ∨ ¬ v 3 ∨ v 1 ∨ ¬ v 6 ∨ v 507 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b568 : ¬ v 568 := u2x0 (d18695 v h) b7
  have b323 : ¬ v 323 := u6x0 (d21216 v h) b568 b33 (neg2 b91) b1 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b570 : v 570 := u5x2 (d10480 v h) (neg2 b275) b1 b568 (neg2 b91)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u3x3 h.g34.c2996 (neg2 b570) (neg2 b347) b9

theorem d21218 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b17 : v 17 := u7x0 (d21202 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b21 : v 21 := u7x0 (d21208 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b63 : ¬ v 63 := u7x0 (d21213 v h) (neg2 b6) b20 b444 b58 b60 (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b8 : ¬ v 8 := u10x0 (d21217 v h) (neg2 b379) b373 (neg2 b5) (neg2 b91) (neg2 b3) b1 (neg2 b6) b507 b508
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b35 : v 35 := u18x1 (d21214 v h) b8 b443 b411 b26 (neg2 b21) (neg2 b92) b94 b4 (neg2 b3) (neg2 b17) (neg2 b101) (neg2 b29) b507 b20 b444 b508 b60
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b34 : ¬ v 34 := u4x0 (d10460 v h) (neg2 b138) (neg2 b91) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u7x7 (d13506 v h) b347 b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d21219 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 35 ∨ v 5 ∨ v 303 ∨ v 351 ∨ v 11 ∨ ¬ v 22 ∨ v 304 ∨ v 352 ∨ ¬ v 69 ∨ v 158 ∨ v 153 ∨ ¬ v 3 ∨ v 6 ∨ v 154 ∨ ¬ v 102 ∨ ¬ v 29 ∨ v 507 ∨ v 20 ∨ v 444 ∨ v 508 ∨ v 223 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b7 : v 7 := u2x1 (d18693 v h) (neg2 b373)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b78 : ¬ v 78 := u9x0 (d20838 v h) b351 b303 b10 b508 b304 b352 b507 (neg2 b84)
  have b4 : v 4 := u9x0 (d20943 v h) (neg2 b85) b6 b544 b444 b543 b411 b443 b60
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b33 : ¬ v 33 := u4x2 h.g5.c425 (neg2 b25) (neg2 b30) (neg2 b38)
  have b40 : ¬ v 40 := u4x3 h.g4.c363 (neg2 b22) (neg2 b24) (neg2 b38)
  exact u8x8 (d14230 v h) (neg2 b59) b40 (neg2 b377) b444 b443 (neg2 b102) b35 b33

theorem d21222 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 373 ∨ v 35 ∨ ¬ v 69 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 101 ∨ v 194 ∨ v 184 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b79 : ¬ v 79 := u7x0 (d18199 v h) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b33 : ¬ v 33 := u8x1 (d20680 v h) b86 b184 b194 b79 (neg2 b3) b35 b6
  have b81 : v 81 := u8x2 (d19100 v h) (neg2 b193) b20 b222 (neg2 b2) (neg2 b18) b247 b9
  exact u7x7 (d19752 v h) b280 (neg2 b81) b33 b328 b373 b138 (neg2 b69)

theorem d21223 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 373 ∨ v 35 ∨ ¬ v 379 ∨ v 5 ∨ v 21 ∨ v 443 ∨ v 444 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b375 : ¬ v 375 := u7x0 (d15166 v h) b35 b5 b443 b508 b444 b33
  have b374 : ¬ v 374 := u7x0 (d15167 v h) b5 b21 b443 b508 b444 b33
  exact u5x5 (d10306 v h) b9 (neg2 b379) b374 b375 b373

theorem d21224 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 21 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b6 : ¬ v 6 := u6x0 (d21218 v h) b20 b444 b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b3 : v 3 := u3x1 (d20706 v h) b68 b138
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b373 : ¬ v 373 := u24x0 (d21219 v h) b35 b5 b303 b351 b11 (neg2 b22) b304 b352 (neg2 b69) b158 b153 (neg2 b3) b6 b154 (neg2 b102) (neg2 b29) b507 b20 b444 b508 b223 (neg2 b2) b60
  have b25 : v 25 := u12x0 (d21222 v h) b373 b35 (neg2 b69) (neg2 b3) b6 (neg2 b101) b194 b184 b20 (neg2 b2) (neg2 b18)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b33 : v 33 := u9x0 (d21223 v h) b373 b35 (neg2 b379) b5 b21 b443 b444 b508
  have b79 : v 79 := u9x0 (d20556 v h) (neg2 b33) b184 b194 b192 b182 (neg2 b3) b35 b6
  have b349 : ¬ v 349 := u3x0 h.g21.c1860 (neg2 b79) b21
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  exact u10x10 (d19270 v h) (neg2 b85) b351 b507 b303 b301 b349 b508 b352 b304 b10

theorem d21225 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b6 : ¬ v 6 := u6x0 (d21218 v h) b20 b444 b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b3 : v 3 := u3x1 (d20706 v h) b68 b138
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b35 : v 35 := u7x0 (d21224 v h) b21 b20 b444 b58 b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b33 : v 33 := u5x1 (d18974 v h) b122 b124 b58 b123
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b81 : ¬ v 81 := u5x1 (d18936 v h) b157 b159 b34 b158
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b382 : v 382 := u2x0 h.g37.c3249 (neg2 b78)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b4 : v 4 := u9x0 (d20943 v h) (neg2 b85) b6 b544 b444 b543 b411 b443 b60
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  exact u8x8 (d14569 v h) b329 (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60

theorem d21226 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b6 : ¬ v 6 := u6x0 (d21218 v h) b20 b444 b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b21 : v 21 := u6x0 (d21225 v h) b20 b444 b58 b60 (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b78 : v 78 := u5x1 (d18841 v h) b26 b154 b152 b153
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b539 : ¬ v 539 := u2x0 h.g30.c2664 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b374 : ¬ v 374 := u11x0 (d21138 v h) b539 b11 (neg2 b93) (neg2 b84) b17 b576 b444 b540 (neg2 b2) (neg2 b18)
  have b4 : v 4 := u9x0 (d20943 v h) (neg2 b85) b6 b544 b444 b543 b411 b443 b60
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b373 : v 373 := u11x0 (d21201 v h) b374 (neg2 b379) b540 (neg2 b380) b11 (neg2 b84) b17 b576 b444 (neg2 b93)
  have b10 : ¬ v 10 := u4x1 h.g2.c178 (neg2 b4) (neg2 b18) (neg2 b21)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b16 : ¬ v 16 := u4x1 h.g2.c181 (neg2 b4) (neg2 b18) (neg2 b24)
  have b7 : v 7 := u2x1 (d18693 v h) (neg2 b373)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b27 : v 27 := u7x1 (d21078 v h) b6 b26 b608 b444 b136 b443
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b35 : ¬ v 35 := u4x2 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b37)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d21227 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 69 ∨ ¬ v 379 ∨ v 35 ∨ v 21 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b63 : ¬ v 63 := u9x4 (d19778 v h) (neg2 b84) b304 b351 b303 b508 b9 b507 b352
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : ¬ v 377 := u9x3 (d21195 v h) (neg2 b5) b35 b34 b63 b540 (neg2 b84) (neg2 b2) (neg2 b376)
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d21228 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 138 ∨ v 118 ∨ ¬ v 33 ∨ ¬ v 69 ∨ v 443 ∨ v 21 ∨ v 34 ∨ v 444 ∨ v 508 ∨ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b576 : v 576 := u9x1 (d20821 v h) b10 b508 b21 b444 (neg2 b138) (neg2 b69) b443 b60
  exact u18x18 (d20825 v h) b10 (neg2 b33) b34 (neg2 b576) b508 b303 b351 b304 b352 (neg2 b29) b507 (neg2 b22) b119 b118 (neg2 b102) (neg2 b84) b58 b60

theorem d21229 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 69 ∨ ¬ v 379 ∨ v 35 ∨ v 21 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b5 : ¬ v 5 := u9x0 (d21227 v h) (neg2 b69) (neg2 b379) b35 b21 b444 b58 b60 (neg2 b18)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b33 : v 33 := u9x0 (d21223 v h) b373 b35 (neg2 b379) b5 b21 b443 b444 b508
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b411 : ¬ v 411 := u9x0 (d19544 v h) b35 b444 b5 b291 (neg2 b84) b443 (neg2 b102) b339
  have b10 : v 10 := u12x0 (d21228 v h) (neg2 b138) b118 (neg2 b33) (neg2 b69) b443 b21 b34 b444 b508 b58 b60
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b79 : v 79 := u16x4 (d20826 v h) b35 b27 (neg2 b10) (neg2 b33) b508 b444 b119 b109 b118 (neg2 b102) b218 b108 (neg2 b69) b58 b443
  have b19 : ¬ v 19 := u11x1 (d14377 v h) (neg2 b79) b508 b575 b21 b34 b507 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  exact u7x7 (d18191 v h) b19 (neg2 b79) b292 b340 b5 b444 (neg2 b69)

theorem d21230 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 379 ∨ v 35 ∨ v 21 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b5 : ¬ v 5 := u9x0 (d21227 v h) (neg2 b69) (neg2 b379) b35 b21 b444 b58 b60 (neg2 b18)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b33 : v 33 := u9x0 (d21223 v h) b373 b35 (neg2 b379) b5 b21 b443 b444 b508
  have b44 : ¬ v 44 := u7x0 (d20014 v h) b98 b91 b58 b124 (neg2 b20) (neg2 b69)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b138 : ¬ v 138 := u10x0 (d21229 v h) (neg2 b69) (neg2 b379) b35 b21 (neg2 b6) b444 b58 b60 (neg2 b18)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b15 : ¬ v 15 := u16x0 (d19590 v h) b157 b179 b5 (neg2 b2) b34 (neg2 b69) b257 b508 b443 b444 b159 b21 (neg2 b102) (neg2 b18) b35
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b81 : v 81 := u5x4 (d18775 v h) b249 b9 b247 b248
  have b213 : v 213 := u4x0 (d18868 v h) b7 b214 b212
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b158 : v 158 := u5x4 (d18936 v h) b157 (neg2 b81) b159 b34
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  exact u7x7 (d12609 v h) (neg2 b323) b444 b1 b5 b17 b540 (neg2 b84)

theorem d21231 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 35 ∨ v 21 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b69 : ¬ v 69 := u9x0 (d21230 v h) (neg2 b379) b35 b21 (neg2 b6) b444 b58 b60 (neg2 b18)
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b17 : v 17 := u3x2 (d18910 v h) b69 b68
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b63 : v 63 := u7x0 (d19288 v h) b21 (neg2 b376) (neg2 b17) (neg2 b18) b444 (neg2 b20)
  exact u7x7 (d16378 v h) (neg2 b379) (neg2 b63) b19 (neg2 b93) b507 b21 b508

theorem d21232 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 63 ∨ v 21 ∨ v 507 ∨ v 444 ∨ v 508 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  exact u9x9 (d19778 v h) (neg2 b84) b304 b351 b303 (neg2 b63) b508 b9 b507 b352

theorem d21233 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ ¬ v 101 ∨ ¬ v 87 ∨ v 291 ∨ v 339 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 337 ∨ v 289 ∨ ¬ v 29 ∨ v 81 ∨ v 35 ∨ v 21 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b27 : v 27 := u9x5 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b337 (neg2 b101) b443
  have b10 : v 10 := u14x3 (d21159 v h) b443 b289 b444 (neg2 b173) b21 b291 b339 (neg2 b102) b81 (neg2 b17) b35 b337 (neg2 b3)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d21234 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 21 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b568 : ¬ v 568 := u2x0 (d18695 v h) b7
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b379 : ¬ v 379 := u8x0 (d21231 v h) b35 b21 (neg2 b6) b444 b58 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b69 : ¬ v 69 := u7x0 (d21232 v h) (neg2 b63) b21 b507 b444 b508 (neg2 b173)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b17 : v 17 := u3x2 (d18910 v h) b69 b68
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b8 : ¬ v 8 := u3x1 (d16358 v h) (neg2 b70) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b323 : ¬ v 323 := u6x0 (d21216 v h) b568 b33 (neg2 b91) b1 b508
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : v 443 := u16x0 (d21233 v h) (neg2 b101) (neg2 b87) b291 b339 (neg2 b17) (neg2 b3) b337 b289 (neg2 b29) b81 b35 b21 (neg2 b6) b444 (neg2 b173)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b88 : v 88 := u10x0 (d16379 v h) (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u10x10 (d18752 v h) (neg2 b88) b301 b349 b507 b303 b351 b352 b304 b508 b37

theorem d21235 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 5 ∨ ¬ v 69 ∨ ¬ v 29 ∨ ¬ v 576 ∨ v 8 ∨ v 21 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b94 : ¬ v 94 := u5x0 (d13751 v h) (neg2 b2) (neg2 b138) (neg2 b5) (neg2 b173)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b24 : ¬ v 24 := u6x0 (d19450 v h) (neg2 b2) b212 (neg2 b20) b213 (neg2 b18)
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b66 : ¬ v 66 := u3x1 h.g35.c3064 (neg2 b576) b24
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b37 : v 37 := u10x1 (d14382 v h) b612 b508 b21 (neg2 b102) b34 b507 (neg2 b138) b411 b60
  have b33 : ¬ v 33 := u4x2 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37)
  have b123 : v 123 := u6x4 (d20000 v h) b98 b33 (neg2 b20) b58 (neg2 b69)
  exact u2x2 h.g8.c694 (neg2 b123) b39

theorem d21236 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 69 ∨ ¬ v 29 ∨ ¬ v 576 ∨ ¬ v 379 ∨ v 8 ∨ v 21 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b138 : ¬ v 138 := u12x0 (d21235 v h) (neg2 b5) (neg2 b69) (neg2 b29) (neg2 b576) b8 b21 (neg2 b6) (neg2 b20) b58 b60 (neg2 b18)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b94 : v 94 := u8x2 (d19849 v h) b8 (neg2 b5) (neg2 b20) (neg2 b18) b138 (neg2 b6) (neg2 b69)
  have b27 : ¬ v 27 := u12x7 (d19373 v h) (neg2 b5) b508 (neg2 b6) b8 (neg2 b137) b373 b507 b4 (neg2 b379) (neg2 b29) (neg2 b69)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d21237 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 21 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : v 35 := u7x0 (d21234 v h) b21 (neg2 b6) b444 b58 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b63 : ¬ v 63 := u7x1 (d16378 v h) (neg2 b379) b19 (neg2 b93) b507 b21 b508
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b17 : ¬ v 17 := u7x3 (d19288 v h) b63 b21 (neg2 b376) (neg2 b18) b444 (neg2 b20)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b5 : ¬ v 5 := u12x0 (d21236 v h) (neg2 b69) (neg2 b29) (neg2 b576) (neg2 b379) b8 b21 (neg2 b6) (neg2 b20) b58 b60 (neg2 b18)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b31)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b10 : v 10 := u18x0 (d20825 v h) (neg2 b33) b34 (neg2 b576) b508 b303 b351 b304 b352 (neg2 b29) b507 (neg2 b22) b119 b118 (neg2 b102) (neg2 b84) b58 b60
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b138 : v 138 := u3x2 (d20706 v h) b68 b3
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b612 : v 612 := u10x0 (d14382 v h) b37 b508 b21 (neg2 b102) b34 b507 (neg2 b138) b411 b60
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  exact u7x7 (d19378 v h) (neg2 b13) (neg2 b612) (neg2 b576) b213 (neg2 b2) (neg2 b18) b212

theorem d21238 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 253 ∨ ¬ v 87 ∨ v 208 ∨ ¬ v 5 ∨ ¬ v 91 ∨ ¬ v 3 ∨ v 337 ∨ v 289 ∨ v 576 ∨ ¬ v 29 ∨ v 19 ∨ v 21 ∨ ¬ v 6 ∨ v 507 ∨ v 444 ∨ v 508 ∨ v 207 ∨ ¬ v 93 ∨ ¬ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b575 : v 575 := u9x0 (d13753 v h) b21 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b27 : v 27 := u9x5 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b337 (neg2 b101) b443
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b61 : ¬ v 61 := u20x16 (d11503 v h) (neg2 b27) b351 (neg2 b29) b208 b443 (neg2 b102) b253 b258 b223 b291 b339 (neg2 b2) (neg2 b6) b207 (neg2 b91) (neg2 b5) (neg2 b3) (neg2 b376) (neg2 b575)
  exact u2x2 h.g26.c2275 b377 b61

theorem d21239 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b568 : ¬ v 568 := u2x0 (d18695 v h) b7
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u7x0 (d21234 v h) b21 (neg2 b6) b444 b58 b60 (neg2 b18)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b379 : ¬ v 379 := u7x0 (d21237 v h) b21 (neg2 b6) b444 b58 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b69 : ¬ v 69 := u7x0 (d21232 v h) (neg2 b63) b21 b507 b444 b508 (neg2 b173)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b17 : v 17 := u3x2 (d18910 v h) b69 b68
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b323 : ¬ v 323 := u6x0 (d21216 v h) b568 b33 (neg2 b91) b1 b508
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : v 443 := u21x0 (d21238 v h) b253 (neg2 b87) b208 (neg2 b5) (neg2 b91) (neg2 b3) b337 b289 b576 (neg2 b29) b19 b21 (neg2 b6) b507 b444 b508 b207 (neg2 b93) (neg2 b2) (neg2 b376)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b88 : v 88 := u10x0 (d16379 v h) (neg2 b65) b95 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) b81 (neg2 b18)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u10x10 (d18752 v h) (neg2 b88) b301 b349 b507 b303 b351 b352 b304 b508 b37

theorem d21240 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 69 ∨ v 35 ∨ ¬ v 21 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b576 : v 576 := u8x1 (d21169 v h) b19 (neg2 b380) b11 b17 b444 b373 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b63 : v 63 := u9x4 (d21195 v h) (neg2 b5) b35 b34 (neg2 b377) b540 (neg2 b84) (neg2 b2) (neg2 b376)
  have b91 : v 91 := u9x0 (d21167 v h) (neg2 b39) (neg2 b31) (neg2 b21) b98 (neg2 b69) (neg2 b20) (neg2 b29) b58
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  exact u9x9 (d19778 v h) (neg2 b84) b304 b351 b303 (neg2 b63) b508 b9 b507 b352

theorem d21241 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 379 ∨ v 35 ∨ ¬ v 21 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b5 : ¬ v 5 := u8x0 (d21240 v h) (neg2 b69) b35 (neg2 b21) b444 b58 b60 (neg2 b18)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b25 : v 25 := u8x1 (d20038 v h) (neg2 b21) (neg2 b29) b118 b208 (neg2 b69) b58 (neg2 b20)
  have b10 : ¬ v 10 := u8x0 (d20836 v h) (neg2 b25) (neg2 b21) (neg2 b29) (neg2 b22) b109 b108 b58
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b24 : ¬ v 24 := u7x5 (d19451 v h) (neg2 b21) (neg2 b2) (neg2 b18) b248 b247 b81
  have b576 : ¬ v 576 := u3x0 h.g35.c3064 (neg2 b66) b24
  have b374 : ¬ v 374 := u11x0 (d21138 v h) b539 b11 (neg2 b93) (neg2 b84) b17 b576 b444 b540 (neg2 b2) (neg2 b18)
  exact u11x11 (d21201 v h) b373 b374 (neg2 b379) b540 (neg2 b380) b11 (neg2 b84) b17 b576 b444 (neg2 b93)

theorem d21242 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 35 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u6x0 (d21239 v h) (neg2 b6) b444 b58 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : ¬ v 69 := u8x0 (d21241 v h) (neg2 b379) b35 (neg2 b21) b444 b58 b60 (neg2 b18)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b17 : v 17 := u3x2 (d18910 v h) b69 b68
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b571 : ¬ v 571 := u3x0 h.g34.c3012 (neg2 b379) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b347 : ¬ v 347 := u11x0 (d13772 v h) b33 b34 b10 b4 (neg2 b92) b571 b411 (neg2 b18) (neg2 b17) b60
  have b63 : ¬ v 63 := u11x1 (d21209 v h) (neg2 b379) b373 b10 (neg2 b92) b4 (neg2 b91) b1 b507 b508 b60
  exact u7x7 (d13506 v h) b347 b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)

theorem d21243 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 29 ∨ v 79 ∨ v 78 ∨ v 35 ∨ ¬ v 21 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b5 : ¬ v 5 := u8x0 (d21240 v h) (neg2 b69) b35 (neg2 b21) b444 b58 b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b31 : ¬ v 31 := u9x2 (d21167 v h) b91 (neg2 b39) (neg2 b21) b98 (neg2 b69) (neg2 b20) (neg2 b29) b58
  have b153 : v 153 := u5x4 (d18841 v h) b26 b78 b154 b152
  exact u2x2 h.g9.c818 (neg2 b153) b31

theorem d21244 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b21 : v 21 := u6x0 (d21239 v h) (neg2 b6) b444 b58 b60 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b379 : ¬ v 379 := u7x0 (d21242 v h) b35 (neg2 b6) b444 b58 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b69 : ¬ v 69 := u10x0 (d21243 v h) (neg2 b29) b79 b78 b35 (neg2 b21) b444 b58 b60 (neg2 b18)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b8 : ¬ v 8 := u3x1 (d16358 v h) (neg2 b70) (neg2 b20)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b94 : ¬ v 94 := u5x0 (d13751 v h) (neg2 b2) (neg2 b138) (neg2 b5) (neg2 b173)
  have b88 : ¬ v 88 := u10x0 (d18752 v h) b301 b349 b507 b303 b351 b352 b304 b508 b37
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b411 : v 411 := u9x7 (d20887 v h) b26 (neg2 b87) b333 b285 (neg2 b101) b331 b283 b60
  have b378 : v 378 := u8x3 (d13532 v h) b95 b10 b9 b252 (neg2 b6) (neg2 b5) b247
  exact u3x3 h.g24.c2168 (neg2 b411) (neg2 b378) b8

theorem d21245 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 612 ∨ ¬ v 379 ∨ ¬ v 102 ∨ v 37 ∨ v 34 ∨ v 508 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d21246 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 5 ∨ ¬ v 22 ∨ ¬ v 29 ∨ v 212 ∨ v 8 ∨ ¬ v 21 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  exact u7x7 (d19850 v h) (neg2 b5) b217 b8 b7 b94 b212 (neg2 b6)

theorem d21247 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 379 ∨ ¬ v 65 ∨ ¬ v 22 ∨ ¬ v 102 ∨ ¬ v 29 ∨ ¬ v 69 ∨ v 8 ∨ ¬ v 21 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b10 : ¬ v 10 := u10x0 (d21246 v h) (neg2 b5) (neg2 b22) (neg2 b29) b212 b8 (neg2 b21) (neg2 b6) b7 (neg2 b173)
  have b137 : ¬ v 137 := u10x8 (d14993 v h) b544 b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b69)
  have b612 : v 612 := u8x1 (d21245 v h) b10 (neg2 b379) (neg2 b102) b37 b34 b508 b60
  have b138 : v 138 := u3x1 (d18962 v h) b137 b136
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b94 : ¬ v 94 := u5x0 (d13751 v h) (neg2 b2) (neg2 b138) (neg2 b5) (neg2 b173)
  exact u13x13 (d21166 v h) (neg2 b5) b94 (neg2 b39) (neg2 b31) (neg2 b21) b8 (neg2 b22) (neg2 b69) (neg2 b6) b7 (neg2 b20) b81 (neg2 b18)

theorem d21248 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 65 ∨ v 208 ∨ ¬ v 69 ∨ v 8 ∨ ¬ v 21 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b5 : ¬ v 5 := u14x0 (d21247 v h) (neg2 b379) (neg2 b65) (neg2 b22) (neg2 b102) (neg2 b29) (neg2 b69) b8 (neg2 b21) (neg2 b6) (neg2 b20) b58 b60 (neg2 b18)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b39 : ¬ v 39 := u9x1 (d21167 v h) b91 (neg2 b31) (neg2 b21) b98 (neg2 b69) (neg2 b20) (neg2 b29) b58
  have b25 : v 25 := u8x1 (d20038 v h) (neg2 b21) (neg2 b29) b118 b208 (neg2 b69) b58 (neg2 b20)
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b10 : ¬ v 10 := u8x0 (d20836 v h) (neg2 b25) (neg2 b21) (neg2 b29) (neg2 b22) b109 b108 b58
  exact u8x8 (d21245 v h) b10 b612 (neg2 b379) (neg2 b102) b37 b34 b508 b60

theorem d21249 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b35 : v 35 := u6x0 (d21244 v h) (neg2 b6) b444 b58 b60 (neg2 b18)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b21 : v 21 := u6x0 (d21239 v h) (neg2 b6) b444 b58 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b576 : v 576 := u8x1 (d21169 v h) b19 (neg2 b380) b11 b17 b444 b373 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b379 : ¬ v 379 := u11x0 (d21248 v h) (neg2 b65) b208 (neg2 b69) b8 (neg2 b21) (neg2 b6) (neg2 b20) b58 b60 (neg2 b18)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b158 : v 158 := u9x0 (d20017 v h) b7 (neg2 b69) b208 b78 (neg2 b20) b34 b8 b58
  have b27 : ¬ v 27 := u9x5 (d19603 v h) b26 b78 b157 b159 b154 b34 (neg2 b35) b152
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b87 : ¬ v 87 := u9x0 (d18757 v h) b339 b289 b444 b291 b27 b337 (neg2 b101) b443
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b91 : v 91 := u9x0 (d21167 v h) (neg2 b39) (neg2 b31) (neg2 b21) b98 (neg2 b69) (neg2 b20) (neg2 b29) b58
  have b5 : ¬ v 5 := u6x0 (d19920 v h) b94 (neg2 b6) b8 b87 b7
  exact u3x3 h.g10.c906 (neg2 b173) (neg2 b91) b5

theorem d21250 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 92 ∨ v 4 ∨ v 1 ∨ v 33 ∨ v 10 ∨ ¬ v 91 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 508 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b568 : ¬ v 568 := u2x0 (d18695 v h) b7
  have b323 : ¬ v 323 := u6x0 (d21216 v h) b568 b33 (neg2 b91) b1 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b63 : ¬ v 63 := u11x1 (d21209 v h) (neg2 b379) b373 b10 (neg2 b92) b4 (neg2 b91) b1 b507 b508 b60
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  exact u7x7 (d13734 v h) b299 b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)

theorem d21251 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b21 : v 21 := u6x0 (d21239 v h) (neg2 b6) b444 b58 b60 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b35 : v 35 := u6x0 (d21244 v h) (neg2 b6) b444 b58 b60 (neg2 b18)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b69 : ¬ v 69 := u6x0 (d21249 v h) (neg2 b6) b444 b58 b60 (neg2 b18)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b17 : v 17 := u3x2 (d18910 v h) b69 b68
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b94 : ¬ v 94 := u5x0 (d13751 v h) (neg2 b2) (neg2 b138) (neg2 b5) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b87 : v 87 := u6x4 (d19920 v h) (neg2 b5) b94 (neg2 b6) b8 b7
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b379 : ¬ v 379 := u12x0 (d21250 v h) (neg2 b92) b4 b1 b33 b10 (neg2 b91) (neg2 b17) (neg2 b20) b508 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b88 : ¬ v 88 := u10x0 (d18752 v h) b301 b349 b507 b303 b351 b352 b304 b508 b37
  have b411 : v 411 := u9x7 (d20887 v h) b26 (neg2 b87) b333 b285 (neg2 b101) b331 b283 b60
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  exact u8x8 (d13532 v h) b95 b10 b9 b378 b252 (neg2 b6) (neg2 b5) b247

theorem d21252 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u5x0 (d21226 v h) b444 b58 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b6 : ¬ v 6 := u5x0 (d21251 v h) b444 b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b3 : v 3 := u3x1 (d20706 v h) b68 b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b539 : ¬ v 539 := u2x0 h.g30.c2664 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b4 : v 4 := u9x0 (d20943 v h) (neg2 b85) b6 b544 b444 b543 b411 b443 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b347 : ¬ v 347 := u8x0 (d13682 v h) (neg2 b378) b9 b1 b540 b373 b7 (neg2 b84)
  have b542 : ¬ v 542 := u7x0 (d11599 v h) b508 (neg2 b379) b373 b9 b1 b507
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u6x1 (d10133 v h) b9 b542 b540 b539 (neg2 b84)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d21253 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 35 ∨ v 310 ∨ v 157 ∨ v 159 ∨ v 63 ∨ ¬ v 379 ∨ v 87 ∨ ¬ v 3 ∨ ¬ v 84 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ ¬ v 27 ∨ v 508 ∨ ¬ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b377 : ¬ v 377 := u9x3 (d21195 v h) (neg2 b5) b35 b34 b63 b540 (neg2 b84) (neg2 b2) (neg2 b376)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b33 : v 33 := u8x0 (d12961 v h) b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  have b542 : ¬ v 542 := u7x0 (d11599 v h) b508 (neg2 b379) b373 b9 b1 b507
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b158 : v 158 := u5x2 (d18849 v h) b78 b157 b34 b159
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b94 : v 94 := u6x1 (d19920 v h) (neg2 b5) (neg2 b6) b8 b87 b7
  have b12 : v 12 := u5x4 (d18802 v h) (neg2 b305) b310 b307 (neg2 b92)
  have b30 : v 30 := u5x4 (d18839 v h) (neg2 b305) b310 b307 (neg2 b94)
  exact u4x4 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d21254 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 21 ∨ ¬ v 379 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ ¬ v 444 ∨ v 508 ∨ v 58 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b5 : ¬ v 5 := u17x0 (d21253 v h) b35 b310 b157 b159 b63 (neg2 b379) b87 (neg2 b3) (neg2 b84) (neg2 b6) b7 b34 (neg2 b27) b508 (neg2 b2) (neg2 b376)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b117 : v 117 := u5x0 (d18940 v h) b25 b118 b119 b58
  have b33 : v 33 := u6x1 (d20000 v h) b98 (neg2 b20) b58 b123 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g1.c90 (neg2 b13) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b542 : ¬ v 542 := u7x0 (d11599 v h) b508 (neg2 b379) b373 b9 b1 b507
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b509 : ¬ v 509 := u3x0 h.g29.c2565 (neg2 b305) b38
  have b413 : ¬ v 413 := u3x0 h.g24.c2187 (neg2 b305) b12
  have b614 : v 614 := u5x2 (d10272 v h) b38 (neg2 b305) b612 (neg2 b102)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  exact u5x5 (d12463 v h) b508 b507 (neg2 b414) b509 (neg2 b614)

theorem d21255 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 379 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ ¬ v 444 ∨ v 508 ∨ v 58 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b35 : v 35 := u12x0 (d21254 v h) b21 (neg2 b379) (neg2 b69) (neg2 b6) b7 b34 (neg2 b444) b508 b58 (neg2 b2) b60
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b91 : v 91 := u8x4 (d19575 v h) (neg2 b35) b25 b119 b33 b124 (neg2 b27) b58
  have b1 : v 1 := u7x5 (d13534 v h) b63 b33 b9 b540 b373 (neg2 b84)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d21256 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 21 ∨ ¬ v 379 ∨ v 217 ∨ ¬ v 3 ∨ v 192 ∨ v 172 ∨ ¬ v 84 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ ¬ v 444 ∨ v 508 ∨ ¬ v 173 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b10 : v 10 := u8x0 (d21245 v h) b612 (neg2 b379) (neg2 b102) b37 b34 b508 b60
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b1 : ¬ v 1 := u7x0 (d19570 v h) b7 b8 b101 b212 b217 (neg2 b3)
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b33 : v 33 := u8x0 (d12961 v h) b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d21257 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 7 ∨ v 34 ∨ ¬ v 444 ∨ v 508 ∨ v 58 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b21 : v 21 := u11x0 (d21255 v h) (neg2 b379) (neg2 b69) (neg2 b6) b7 b34 (neg2 b444) b508 b58 (neg2 b2) b60
  have b35 : v 35 := u15x0 (d21256 v h) (neg2 b21) (neg2 b379) b217 (neg2 b3) b192 b172 (neg2 b84) (neg2 b6) b7 b34 (neg2 b444) b508 (neg2 b173) b60
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b1 : v 1 := u8x6 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 (neg2 b84)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b101 : v 101 := u7x3 (d19570 v h) (neg2 b1) b7 b8 b212 b217 (neg2 b3)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b98 : v 98 := u8x0 (d14397 v h) b58 (neg2 b35) b91 (neg2 b27) (neg2 b61) b33 b25
  have b124 : v 124 := u8x5 (d19575 v h) (neg2 b35) b25 b119 b33 b91 (neg2 b27) b58
  have b13 : v 13 := u5x1 (d19561 v h) (neg2 b98) b79 (neg2 b35) (neg2 b84)
  have b208 : v 208 := u4x2 (d18966 v h) (neg2 b98) b7 b207
  have b243 : v 243 := u3x2 (d18846 v h) (neg2 b98) b9
  have b102 : ¬ v 102 := u2x1 h.g8.c696 (neg2 b124)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b81 : ¬ v 81 := u7x1 (d19752 v h) b280 b33 b328 b373 b138 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  exact u5x5 (d18782 v h) b252 b81 b10 b254 b253

theorem d21258 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 6 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b444 : v 444 := u4x0 (d21252 v h) b58 b60 (neg2 b18)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b379 : ¬ v 379 := u10x0 (d21257 v h) (neg2 b69) (neg2 b6) b7 b34 (neg2 b444) b508 b58 (neg2 b2) b60
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b35 : ¬ v 35 := u10x2 (d21185 v h) b17 (neg2 b6) (neg2 b444) b612 b81 (neg2 b63) b58 (neg2 b2) (neg2 b18)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b118 : v 118 := u7x2 (d19573 v h) b98 (neg2 b21) b25 (neg2 b29) b58 (neg2 b69)
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  exact u9x9 (d19778 v h) (neg2 b84) b304 b351 b303 (neg2 b63) b508 b9 b507 b352

theorem d21259 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b444 : v 444 := u4x0 (d21252 v h) b58 b60 (neg2 b18)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b69 : ¬ v 69 := u5x0 (d21258 v h) (neg2 b6) b58 b60 (neg2 b18)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b375 : ¬ v 375 := u3x1 (d9443 v h) (neg2 b411) (neg2 b70)
  have b374 : ¬ v 374 := u3x2 (d9447 v h) (neg2 b70) (neg2 b411)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b380 : ¬ v 380 := u10x1 (d11729 v h) (neg2 b63) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b64 : ¬ v 64 := u4x0 (d19383 v h) (neg2 b21) (neg2 b29) (neg2 b444)
  exact u2x2 h.g30.c2653 b380 b64

theorem d21260 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b6 : ¬ v 6 := u4x0 (d21259 v h) b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u4x0 (d21252 v h) b58 b60 (neg2 b18)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b3 : v 3 := u3x1 (d20706 v h) b68 b138
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b81 : ¬ v 81 := u5x1 (d18936 v h) b157 b159 b34 b158
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b213 : v 213 := u6x4 (d19450 v h) (neg2 b24) (neg2 b2) b212 (neg2 b20) (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b248 : v 248 := u5x3 (d18775 v h) b249 b9 b247 b81
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b33 : v 33 := u7x1 (d13534 v h) b63 b9 b540 b373 b1 (neg2 b84)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b281 : v 281 := u8x0 (d19298 v h) (neg2 b3) b60 (neg2 b378) (neg2 b35) (neg2 b33) b8 (neg2 b377)
  exact u6x6 (d18804 v h) (neg2 b281) b283 b4 (neg2 b85) b286 b285

theorem d21261 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 379 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b444 : v 444 := u4x0 (d21252 v h) b58 b60 (neg2 b18)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u4x0 (d21260 v h) b58 b60 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b6 : ¬ v 6 := u4x0 (d21259 v h) b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b10 : v 10 := u8x0 (d21245 v h) b612 (neg2 b379) (neg2 b102) b37 b34 b508 b60
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u3x1 (d18671 v h) (neg2 b22) (neg2 b20)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b509 : v 509 := u11x0 (d19024 v h) b4 b508 b612 (neg2 b378) (neg2 b102) (neg2 b85) b34 b544 b8 b507
  have b299 : ¬ v 299 := u6x2 (d11689 v h) b9 (neg2 b347) b540 b539 (neg2 b84)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d21263 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 78 ∨ v 232 ∨ ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 37 ∨ ¬ v 69 ∨ ¬ v 85 ∨ ¬ v 3 ∨ v 507 ∨ v 7 ∨ v 34 ∨ v 508 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b612 : v 612 := u7x6 (d12167 v h) (neg2 b281) b37 b34 b507 (neg2 b102) b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b1 : v 1 := u8x3 (d13682 v h) (neg2 b347) (neg2 b378) b9 b540 b373 b7 (neg2 b84)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b285 : ¬ v 285 := u8x0 (d19856 v h) (neg2 b35) b232 (neg2 b5) b34 b81 b9 (neg2 b69)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  exact u6x6 (d19048 v h) b414 (neg2 b85) b4 (neg2 b78) b285 b286

theorem d21264 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 379 ∨ ¬ v 21 ∨ ¬ v 69 ∨ ¬ v 137 ∨ v 544 ∨ v 373 ∨ v 507 ∨ ¬ v 20 ∨ v 508 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  exact u10x10 (d14993 v h) b544 b508 (neg2 b379) b9 b4 b10 b373 b507 (neg2 b137) (neg2 b69)

theorem d21265 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 232 ∨ ¬ v 5 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 35 ∨ v 37 ∨ ¬ v 69 ∨ ¬ v 85 ∨ ¬ v 3 ∨ v 6 ∨ v 7 ∨ v 34 ∨ v 508 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b281 : ¬ v 281 := u15x0 (d21263 v h) (neg2 b78) b232 (neg2 b5) (neg2 b102) (neg2 b35) b37 (neg2 b69) (neg2 b85) (neg2 b3) b507 b7 b34 b508 (neg2 b2)
  exact u7x7 (d19418 v h) b281 b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)

theorem d21266 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 102 ∨ v 8 ∨ ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 137 ∨ v 6 ∨ v 7 ∨ v 34 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 508 ∨ v 58 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b3 : v 3 := u3x1 (d20706 v h) b68 b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b232 : ¬ v 232 := u2x0 h.g13.c1117 b87
  have b78 : ¬ v 78 := u16x0 (d21265 v h) b232 (neg2 b5) (neg2 b102) b8 (neg2 b35) b37 (neg2 b69) (neg2 b85) (neg2 b3) b6 b7 b34 b508 (neg2 b2) b60
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b29 : ¬ v 29 := u12x10 (d21189 v h) b159 b78 b92 b17 b34 (neg2 b35) (neg2 b27) b26 (neg2 b21) (neg2 b20) b58
  have b208 : v 208 := u9x3 (d20017 v h) b158 b7 (neg2 b69) b78 (neg2 b20) b34 b8 b58
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : v 114 := u5x1 (d18880 v h) b112 b113 b58 b17
  exact u2x2 h.g7.c667 (neg2 b114) b98

theorem d21267 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 379 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b444 : v 444 := u4x0 (d21252 v h) b58 b60 (neg2 b18)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b6 : ¬ v 6 := u4x0 (d21259 v h) b58 b60 (neg2 b18)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b21 : v 21 := u4x0 (d21260 v h) b58 b60 (neg2 b18)
  have b35 : v 35 := u5x0 (d21261 v h) (neg2 b379) b58 b60 (neg2 b18)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b8 : ¬ v 8 := u11x0 (d21264 v h) (neg2 b379) (neg2 b21) (neg2 b69) (neg2 b137) b544 b373 b507 (neg2 b20) b508 (neg2 b18)
  have b5 : ¬ v 5 := u15x0 (d21266 v h) (neg2 b102) b8 (neg2 b35) (neg2 b21) (neg2 b137) b6 b7 b34 (neg2 b27) (neg2 b20) b508 b58 (neg2 b2) b60
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b583 : ¬ v 583 := u3x0 h.g35.c3132 (neg2 b376) b34
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b78 : v 78 := u12x1 (d21189 v h) b159 b92 b17 b34 (neg2 b35) (neg2 b27) b26 (neg2 b21) (neg2 b20) (neg2 b29) b58
  have b98 : v 98 := u11x0 (d19123 v h) (neg2 b21) b123 b17 b113 (neg2 b20) (neg2 b35) b118 (neg2 b29) (neg2 b27) b58
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b243 : v 243 := u3x2 (d18846 v h) (neg2 b98) b9
  have b281 : v 281 := u7x0 (d19418 v h) b60 b6 (neg2 b378) b8 (neg2 b377) (neg2 b35)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b586 : v 586 := u6x2 (d10221 v h) (neg2 b281) b34 (neg2 b95) b584 b583
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u3x3 h.g36.c3160 (neg2 b586) (neg2 b347) b37

theorem d21268 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 379 ∨ ¬ v 84 ∨ v 373 ∨ v 540 ∨ v 507 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b542 : ¬ v 542 := u7x0 (d11599 v h) b508 (neg2 b379) b373 b9 b1 b507
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b299 : ¬ v 299 := u6x1 (d10133 v h) b9 b542 b540 b539 (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u3x3 h.g23.c2068 (neg2 b375) (neg2 b347) b9

theorem d21269 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 101 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : ¬ v 94 := u3x1 (d19526 v h) (neg2 b101) b29
  exact u2x2 h.g12.c1043 (neg2 b208) b94

theorem d21270 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b21 : v 21 := u4x0 (d21260 v h) b58 b60 (neg2 b18)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b6 : ¬ v 6 := u4x0 (d21259 v h) b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b444 : v 444 := u4x0 (d21252 v h) b58 b60 (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b3 : v 3 := u3x1 (d20706 v h) b68 b138
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b35 : v 35 := u5x0 (d21261 v h) (neg2 b379) b58 b60 (neg2 b18)
  have b8 : ¬ v 8 := u11x0 (d21264 v h) (neg2 b379) (neg2 b21) (neg2 b69) (neg2 b137) b544 b373 b507 (neg2 b20) b508 (neg2 b18)
  have b1 : v 1 := u7x0 (d21268 v h) (neg2 b379) (neg2 b84) b373 b540 b507 b508
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b101 : v 101 := u7x3 (d19570 v h) (neg2 b1) b7 b8 b212 b217 (neg2 b3)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u3x0 (d21269 v h) (neg2 b101) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b102 : ¬ v 102 := u6x1 (d21267 v h) (neg2 b29) (neg2 b379) b58 b60 (neg2 b18)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b91 : ¬ v 91 := u3x1 h.g13.c1182 (neg2 b243) b9
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b78 : ¬ v 78 := u7x1 (d18369 v h) (neg2 b95) (neg2 b85) b4 b26 b34 (neg2 b101)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b98 : v 98 := u11x0 (d19123 v h) (neg2 b21) b123 b17 b113 (neg2 b20) (neg2 b35) b118 (neg2 b29) (neg2 b27) b58
  have b159 : v 159 := u8x4 (d19602 v h) b26 b92 b78 b34 b154 (neg2 b27) (neg2 b35)
  have b13 : v 13 := u5x1 (d19561 v h) (neg2 b98) b79 (neg2 b35) (neg2 b84)
  have b99 : v 99 := u2x1 h.g9.c833 (neg2 b159)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b184 : ¬ v 184 := u2x0 h.g11.c944 (neg2 b99)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  exact u5x5 (d18892 v h) b183 b184 b182 b79 b6

theorem d21271 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 78 ∨ v 17 ∨ v 158 ∨ v 34 ∨ ¬ v 20 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u3x3 (d18671 v h) (neg2 b22) (neg2 b38) (neg2 b20)

theorem d21272 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b508 : ¬ v 508 := u4x0 (d21190 v h) b58 b60 (neg2 b18)
  have b444 : v 444 := u4x0 (d21252 v h) b58 b60 (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b6 : ¬ v 6 := u4x0 (d21259 v h) b58 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b21 : v 21 := u4x0 (d21260 v h) b58 b60 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b379 : ¬ v 379 := u4x0 (d21270 v h) b58 b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b243 : v 243 := u7x0 (d21271 v h) b78 b17 b158 b34 (neg2 b20) b58
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b91 : ¬ v 91 := u3x1 h.g13.c1182 (neg2 b243) b9
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b98 : v 98 := u11x0 (d19123 v h) (neg2 b21) b123 b17 b113 (neg2 b20) (neg2 b35) b118 (neg2 b29) (neg2 b27) b58
  have b304 : ¬ v 304 := u3x0 h.g17.c1507 (neg2 b98) b9
  have b352 : ¬ v 352 := u3x0 h.g21.c1879 (neg2 b98) b9
  exact u9x9 (d19778 v h) (neg2 b84) b304 b351 b303 (neg2 b63) b508 b9 b507 b352

theorem d21273 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 63 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d21274 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 79 ∨ v 5 ∨ v 17 ∨ ¬ v 34 ∨ v 35 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u9x9 (d20482 v h) b100 (neg2 b34) b193 b178 (neg2 b2) b35 b5 (neg2 b58) b79

theorem d21275 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 194 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b5 : ¬ v 5 := u10x0 (d20642 v h) b17 (neg2 b2) b373 (neg2 b58) (neg2 b378) b444 b21 (neg2 b18) b35
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b173 : ¬ v 173 := u9x0 (d21274 v h) b79 b5 b17 (neg2 b34) b35 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d21276 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 95 ∨ v 33 ∨ v 1 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 61 ∨ v 69 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b88 : ¬ v 88 := u9x0 (d20853 v h) b325 b277 b327 b279 b328 b280 b33 (neg2 b58)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b10 : v 10 := u8x7 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252
  have b8 : ¬ v 8 := u9x0 (d21015 v h) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)
  exact u11x11 (d21040 v h) (neg2 b3) (neg2 b17) b8 (neg2 b138) b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443 (neg2 b18)

theorem d21277 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 3 ∨ v 8 ∨ ¬ v 5 ∨ v 253 ∨ ¬ v 173 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b10 : ¬ v 10 := u13x9 (d21017 v h) (neg2 b173) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b29) b444 (neg2 b58) b443
  exact u5x5 (d18782 v h) b252 b81 b10 b254 b253

theorem d21278 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 8 ∨ ¬ v 5 ∨ v 95 ∨ ¬ v 173 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b15 : ¬ v 15 := u13x0 (d21277 v h) (neg2 b3) b8 (neg2 b5) b253 (neg2 b173) (neg2 b17) (neg2 b102) (neg2 b508) (neg2 b6) b20 b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b247 : v 247 := u5x2 (d18776 v h) b9 b249 b248 (neg2 b58)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b10 : v 10 := u8x7 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252
  exact u13x13 (d21017 v h) (neg2 b173) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b29) (neg2 b10) b444 (neg2 b58) b443

theorem d21279 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 5 ∨ ¬ v 68 ∨ v 95 ∨ ¬ v 173 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 7 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b3 : ¬ v 3 := u13x0 (d21278 v h) b8 (neg2 b5) b95 (neg2 b173) (neg2 b17) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b94 : v 94 := u7x4 (d19850 v h) (neg2 b5) b217 b8 b7 b212 (neg2 b6)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  exact u8x8 (d18422 v h) b3 b154 b544 b26 (neg2 b27) b153 (neg2 b68) (neg2 b6)

theorem d21280 (v : Nat → Prop) (h : Inputs v) : v 212 ∨ v 94 ∨ ¬ v 3 ∨ v 10 ∨ ¬ v 5 ∨ v 253 ∨ ¬ v 17 ∨ v 7 ∨ v 81 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : ¬ v 212 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b222 : v 222 := u7x6 (d19083 v h) b7 b94 (neg2 b18) b20 (neg2 b2) b212
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u5x5 (d18782 v h) b252 b81 b10 b254 b253

theorem d21281 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 3 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 68 ∨ v 253 ∨ ¬ v 17 ∨ v 7 ∨ v 81 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b212 : v 212 := u13x0 (d21280 v h) b94 (neg2 b3) b10 (neg2 b5) b253 (neg2 b17) b7 b81 (neg2 b6) b20 (neg2 b2) (neg2 b18)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  exact u10x10 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b253 b252 b217 b20 (neg2 b68) b10

theorem d21282 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 68 ∨ v 95 ∨ v 328 ∨ v 280 ∨ v 33 ∨ ¬ v 17 ∨ v 7 ∨ v 81 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b27 : v 27 := u8x7 (d18756 v h) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b94 : v 94 := u13x0 (d21281 v h) (neg2 b3) b10 (neg2 b5) (neg2 b68) b253 (neg2 b17) b7 b81 (neg2 b6) b20 (neg2 b2) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b88 : ¬ v 88 := u9x0 (d20853 v h) b325 b277 b327 b279 b328 b280 b33 (neg2 b58)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u8x8 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10

theorem d21283 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 95 ∨ ¬ v 173 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 7 ∨ v 61 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b68 : v 68 := u14x0 (d21276 v h) b95 b33 b1 (neg2 b17) (neg2 b102) b61 b69 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b18)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : v 8 := u14x0 (d21279 v h) (neg2 b5) (neg2 b68) b95 (neg2 b173) (neg2 b17) (neg2 b102) b7 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b10 : ¬ v 10 := u9x6 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 b21 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b3 : ¬ v 3 := u17x0 (d21282 v h) b10 (neg2 b8) (neg2 b5) (neg2 b68) b95 b328 b280 b33 (neg2 b17) b7 b81 (neg2 b6) b21 b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d21284 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 8 ∨ v 289 ∨ v 337 ∨ ¬ v 173 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b10 : v 10 := u14x3 (d21159 v h) b443 b289 b444 (neg2 b173) b21 b291 b339 (neg2 b102) b81 (neg2 b17) b35 b337 (neg2 b3)
  have b87 : ¬ v 87 := u16x2 (d21233 v h) b443 (neg2 b101) b291 b339 (neg2 b17) (neg2 b3) b337 b289 (neg2 b29) b81 b35 b21 (neg2 b6) b444 (neg2 b173)
  have b217 : v 217 := u12x5 (d21021 v h) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d21285 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 10 ∨ v 5 ∨ ¬ v 173 ∨ v 59 ∨ ¬ v 102 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b27 : ¬ v 27 := u11x7 (d18589 v h) b95 b88 b252 (neg2 b29) b81 (neg2 b377) b59 b5 (neg2 b6) b10
  have b24 : v 24 := u12x1 (d19831 v h) b35 b339 (neg2 b101) b27 b444 b21 b257 b20 b291 b443 (neg2 b93)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d21286 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 193 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 12 ∨ v 289 ∨ v 337 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 35 ∨ v 608 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b79 : v 79 := u10x5 (d18257 v h) b35 b193 b19 (neg2 b93) (neg2 b102) b289 b337 b443 b444
  exact u13x13 (d20830 v h) b19 (neg2 b79) b27 b608 b340 b292 b607 b30 (neg2 b101) b444 b291 b339 b443

theorem d21287 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 26 ∨ ¬ v 12 ∨ v 252 ∨ v 10 ∨ ¬ v 173 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : v 17 := u9x0 (d21275 v h) b194 (neg2 b34) b35 (neg2 b508) b21 b20 b60 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b5 : ¬ v 5 := u14x0 (d21283 v h) b95 (neg2 b173) b33 (neg2 b17) (neg2 b102) b7 b61 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b193 : ¬ v 193 := u11x0 (d21018 v h) (neg2 b34) (neg2 b26) (neg2 b101) b27 b576 b608 b444 (neg2 b58) b443 (neg2 b18)
  have b22 : ¬ v 22 := u16x0 (d21286 v h) b193 b27 (neg2 b26) (neg2 b12) b289 b337 (neg2 b101) (neg2 b93) (neg2 b102) b35 b608 (neg2 b6) b444 (neg2 b58) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b212 : v 212 := u7x5 (d19083 v h) b7 b94 (neg2 b18) b20 (neg2 b2) b222
  have b19 : ¬ v 19 := u9x6 (d20958 v h) b81 b253 b258 b257 b252 (neg2 b6) b10 b21
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u9x9 (d19763 v h) (neg2 b87) b339 (neg2 b58) b5 b443 b27 (neg2 b101) b444 b291

theorem d21288 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 8 ∨ ¬ v 173 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : v 17 := u9x0 (d21275 v h) b194 (neg2 b34) b35 (neg2 b508) b21 b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b68 : v 68 := u14x0 (d21276 v h) b95 b33 b1 (neg2 b17) (neg2 b102) b61 b69 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b5 : ¬ v 5 := u14x0 (d21283 v h) b95 (neg2 b173) b33 (neg2 b17) (neg2 b102) b7 b61 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b3 : ¬ v 3 := u13x0 (d21284 v h) b8 b289 b337 (neg2 b173) (neg2 b17) (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b138 : ¬ v 138 := u13x0 (d21285 v h) b10 b5 (neg2 b173) b59 (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b26 : v 26 := u13x8 (d21100 v h) (neg2 b85) b253 (neg2 b101) b223 b3 b10 b20 (neg2 b68) (neg2 b508) (neg2 b58) b60 (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b27 : v 27 := u15x0 (d21287 v h) (neg2 b26) (neg2 b12) b252 b10 (neg2 b173) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b4 : v 4 := u11x4 (d18451 v h) b60 b608 (neg2 b101) b25 b3 b544 (neg2 b85) (neg2 b27) (neg2 b58) (neg2 b6)
  exact u4x4 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d21289 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 94 ∨ v 7 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  exact u7x7 (d19083 v h) b7 b94 (neg2 b18) b20 (neg2 b2) b212 b222

theorem d21290 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 173 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : v 17 := u9x0 (d21275 v h) b194 (neg2 b34) b35 (neg2 b508) b21 b20 b60 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b5 : ¬ v 5 := u14x0 (d21283 v h) b95 (neg2 b173) b33 (neg2 b17) (neg2 b102) b7 b61 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b68 : v 68 := u14x0 (d21276 v h) b95 b33 b1 (neg2 b17) (neg2 b102) b61 b69 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b3 : ¬ v 3 := u13x0 (d21284 v h) b8 b289 b337 (neg2 b173) (neg2 b17) (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b10 : v 10 := u12x0 (d21288 v h) b8 (neg2 b173) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  have b138 : ¬ v 138 := u9x0 (d18217 v h) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b193 : ¬ v 193 := u11x0 (d21018 v h) (neg2 b34) (neg2 b26) (neg2 b101) b27 b576 b608 b444 (neg2 b58) b443 (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b16 : v 16 := u10x1 (d21106 v h) b544 (neg2 b101) (neg2 b85) b3 b4 b25 b608 (neg2 b58) b60
  have b22 : ¬ v 22 := u16x0 (d21286 v h) b193 b27 (neg2 b26) (neg2 b12) b289 b337 (neg2 b101) (neg2 b93) (neg2 b102) b35 b608 (neg2 b6) b444 (neg2 b58) (neg2 b18)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b79 : ¬ v 79 := u8x4 (d17987 v h) b22 b544 b310 b358 (neg2 b93) (neg2 b85) b543
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b19 : v 19 := u10x2 (d18257 v h) b35 b193 (neg2 b93) (neg2 b102) b79 b289 b337 b443 b444
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d21291 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 10 ∨ v 289 ∨ v 337 ∨ ¬ v 173 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 35 ∨ v 81 ∨ ¬ v 6 ∨ v 21 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u14x14 (d21159 v h) b443 b289 b444 b10 (neg2 b173) b21 b291 b339 (neg2 b102) b81 (neg2 b17) b35 b337 (neg2 b3)

theorem d21292 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : v 17 := u9x0 (d21275 v h) b194 (neg2 b34) b35 (neg2 b508) b21 b20 b60 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b68 : v 68 := u14x0 (d21276 v h) b95 b33 b1 (neg2 b17) (neg2 b102) b61 b69 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b18)
  have b5 : ¬ v 5 := u14x0 (d21283 v h) b95 (neg2 b173) b33 (neg2 b17) (neg2 b102) b7 b61 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b8 : v 8 := u11x0 (d21290 v h) (neg2 b173) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b4 : ¬ v 4 := u3x0 (d18685 v h) (neg2 b34) (neg2 b8)
  have b10 : ¬ v 10 := u9x6 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 b21 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b138 : ¬ v 138 := u13x0 (d21285 v h) b10 b5 (neg2 b173) b59 (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b3 : ¬ v 3 := u13x0 (d21291 v h) b10 b289 b337 (neg2 b173) (neg2 b17) (neg2 b102) b35 b81 (neg2 b6) b21 b444 b443
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b26 : v 26 := u13x8 (d21100 v h) (neg2 b85) b253 (neg2 b101) b223 b3 b10 b20 (neg2 b68) (neg2 b508) (neg2 b58) b60 (neg2 b18)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b27 : v 27 := u15x0 (d21287 v h) (neg2 b26) (neg2 b12) b252 b10 (neg2 b173) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  exact u8x8 (d15198 v h) b323 (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59

theorem d21293 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 3 ∨ v 19 ∨ v 193 ∨ ¬ v 68 ∨ ¬ v 172 ∨ v 59 ∨ v 277 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ v 612 ∨ ¬ v 6 ∨ v 444 ∨ v 443 ∨ ¬ v 378 ∨ ¬ v 380 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b89 : v 89 := u5x0 (d18882 v h) (neg2 b275) b277 b279 b280
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b43 : v 43 := u3x2 h.g10.c903 (neg2 b172) (neg2 b89)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b289 : v 289 := u6x2 (d18911 v h) (neg2 b287) b292 b19 b291 (neg2 b86)
  exact u2x2 h.g16.c1394 (neg2 b289) b82

theorem d21294 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 8 ∨ v 19 ∨ v 193 ∨ ¬ v 68 ∨ ¬ v 172 ∨ v 277 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b95 : ¬ v 95 := u19x0 (d21293 v h) (neg2 b3) b19 b193 (neg2 b68) (neg2 b172) b59 b277 b33 (neg2 b102) (neg2 b34) b35 b612 (neg2 b6) b444 b443 (neg2 b378) (neg2 b380) (neg2 b2)
  have b10 : v 10 := u8x7 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b217 : v 217 := u12x5 (d21021 v h) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b20 (neg2 b508) (neg2 b10) b444 (neg2 b58) b443
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d21295 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 19 ∨ ¬ v 5 ∨ v 193 ∨ ¬ v 68 ∨ ¬ v 172 ∨ v 138 ∨ v 277 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 2 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b3 : ¬ v 3 := u18x0 (d21294 v h) b8 b19 b193 (neg2 b68) (neg2 b172) b277 b33 (neg2 b17) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b2)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b305 : ¬ v 305 := u2x1 h.g24.c2121 (neg2 b401)
  have b275 : v 275 := u2x1 h.g24.c2120 (neg2 b401)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b38 : ¬ v 38 := u3x2 (d18689 v h) (neg2 b46) (neg2 b44)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d21296 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : v 17 := u9x0 (d21275 v h) b194 (neg2 b34) b35 (neg2 b508) b21 b20 b60 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b173 : ¬ v 173 := u10x0 (d21292 v h) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b8 : v 8 := u20x0 (d21295 v h) b19 (neg2 b5) b193 (neg2 b68) (neg2 b172) b138 b277 b33 (neg2 b17) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b2) b60
  have b10 : ¬ v 10 := u9x6 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 b21 (neg2 b58)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b95 : ¬ v 95 := u19x0 (d21293 v h) (neg2 b3) b19 b193 (neg2 b68) (neg2 b172) b59 b277 b33 (neg2 b102) (neg2 b34) b35 b612 (neg2 b6) b444 b443 (neg2 b378) (neg2 b380) (neg2 b2)
  exact u17x17 (d21282 v h) (neg2 b3) b10 (neg2 b8) (neg2 b5) (neg2 b68) b95 b328 b280 b33 (neg2 b17) b7 b81 (neg2 b6) b21 b20 b60 (neg2 b18)

theorem d21297 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b173 : ¬ v 173 := u10x0 (d21292 v h) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : v 17 := u9x0 (d21275 v h) b194 (neg2 b34) b35 (neg2 b508) b21 b20 b60 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : v 8 := u20x0 (d21295 v h) b19 (neg2 b5) b193 (neg2 b68) (neg2 b172) b138 b277 b33 (neg2 b17) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b2) b60
  have b10 : ¬ v 10 := u9x6 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 b21 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b3 : ¬ v 3 := u11x0 (d21296 v h) (neg2 b5) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b44) (neg2 b46)

theorem d21298 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 193 ∨ ¬ v 68 ∨ ¬ v 172 ∨ v 277 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b95 : ¬ v 95 := u19x0 (d21293 v h) (neg2 b3) b19 b193 (neg2 b68) (neg2 b172) b59 b277 b33 (neg2 b102) (neg2 b34) b35 b612 (neg2 b6) b444 b443 (neg2 b378) (neg2 b380) (neg2 b2)
  have b8 : v 8 := u18x1 (d21294 v h) (neg2 b3) b19 b193 (neg2 b68) (neg2 b172) b277 b33 (neg2 b17) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b2)
  have b10 : v 10 := u8x7 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252
  exact u9x9 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)

theorem d21300 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 137 ∨ v 289 ∨ v 337 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 35 ∨ v 444 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : ¬ v 19 := u10x8 (d18466 v h) (neg2 b95) b35 (neg2 b137) (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  exact u9x9 (d18265 v h) b35 (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444

theorem d21301 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : v 17 := u9x0 (d21275 v h) b194 (neg2 b34) b35 (neg2 b508) b21 b20 b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b173 : ¬ v 173 := u10x0 (d21292 v h) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b5 : ¬ v 5 := u10x0 (d21297 v h) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b3 : ¬ v 3 := u16x0 (d21298 v h) b193 (neg2 b68) (neg2 b172) b277 b33 (neg2 b17) (neg2 b102) (neg2 b34) b35 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58) (neg2 b2)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b95 : ¬ v 95 := u10x0 (d21300 v h) (neg2 b137) b289 b337 (neg2 b86) (neg2 b102) b35 b444 b443 (neg2 b18)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d21302 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 35 ∨ ¬ v 508 ∨ v 21 ∨ v 444 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d21303 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 59 ∨ v 5 ∨ v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d21304 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 177 ∨ v 5 ∨ v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d21305 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 3 ∨ ¬ v 172 ∨ v 138 ∨ v 5 ∨ ¬ v 68 ∨ ¬ v 19 ∨ v 17 ∨ v 34 ∨ ¬ v 102 ∨ v 61 ∨ v 35 ∨ v 612 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b137 : ¬ v 137 := u10x2 (d18466 v h) (neg2 b95) b35 (neg2 b102) b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b287 : v 287 := u11x0 (d18409 v h) b340 b17 (neg2 b3) b339 b61 (neg2 b172) b337 b443 b444 (neg2 b6)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d21306 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 247 ∨ v 257 ∨ v 81 ∨ v 21 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b249 : v 249 := u5x1 (d18776 v h) b9 b247 b248 (neg2 b58)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d21307 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b34 : ¬ v 34 := u9x1 (d21301 v h) (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b5 : ¬ v 5 := u10x0 (d20642 v h) b17 (neg2 b2) b373 (neg2 b58) (neg2 b378) b444 b21 (neg2 b18) b35
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b177 : ¬ v 177 := u7x0 (d21303 v h) b59 b5 b17 b20 b60 (neg2 b18)
  have b173 : ¬ v 173 := u7x0 (d21304 v h) b177 b5 b17 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b95 : v 95 := u7x0 (d21306 v h) b247 b257 b81 b21 b60 (neg2 b18)
  have b137 : ¬ v 137 := u10x2 (d18466 v h) (neg2 b95) b35 (neg2 b102) b289 b337 b443 b444 (neg2 b19) (neg2 b18)
  have b3 : ¬ v 3 := u17x1 (d21305 v h) (neg2 b95) (neg2 b172) b138 b5 (neg2 b68) (neg2 b19) b17 b34 (neg2 b102) b61 b35 b612 (neg2 b6) b444 (neg2 b58) (neg2 b18)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  exact u2x2 h.g8.c752 (neg2 b136) b78

theorem d21308 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 173 ∨ ¬ v 5 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b17 : v 17 := u8x0 (d21307 v h) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b8 : v 8 := u13x1 (d21278 v h) (neg2 b3) (neg2 b5) b95 (neg2 b173) (neg2 b17) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u14x14 (d21283 v h) (neg2 b5) b95 (neg2 b173) b33 (neg2 b17) (neg2 b102) b7 b61 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)

theorem d21309 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 95 ∨ v 81 ∨ v 21 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u7x7 (d21306 v h) b95 b247 b257 b81 b21 b60 (neg2 b18)

theorem d21310 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 102 ∨ v 61 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b572 : v 572 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b8 : v 8 := u2x1 (d18697 v h) (neg2 b572)
  have b10 : v 10 := u3x2 h.g34.c3021 (neg2 b572) (neg2 b63)
  exact u9x9 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)

theorem d21311 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 5 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b572 : ¬ v 572 := u8x0 (d21310 v h) (neg2 b102) b61 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58)
  have b34 : ¬ v 34 := u9x1 (d21301 v h) (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b3 : ¬ v 3 := u10x0 (d21308 v h) (neg2 b173) (neg2 b5) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b68 : v 68 := u3x0 (d18770 v h) b69 b3
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b157 : ¬ v 157 := u2x0 h.g9.c828 (neg2 b88)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  exact u5x5 (d18849 v h) b78 b157 b158 b34 b159

theorem d21313 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 38 ∨ v 79 ∨ v 247 ∨ ¬ v 86 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 17 ∨ v 34 ∨ ¬ v 102 ∨ v 612 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b101 : v 101 := u7x0 (d20207 v h) b217 b222 b20 (neg2 b17) b8 (neg2 b3)
  have b94 : v 94 := u7x1 (d19059 v h) b8 (neg2 b3) b217 b20 (neg2 b17) b222
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b27 : ¬ v 27 := u11x4 (d20906 v h) (neg2 b16) (neg2 b5) (neg2 b86) (neg2 b94) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b30 : ¬ v 30 := u10x2 (d21118 v h) b15 b24 (neg2 b38) (neg2 b94) b247 (neg2 b86) (neg2 b102) b612 (neg2 b58)
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  exact u2x2 h.g11.c953 (neg2 b187) b30

theorem d21314 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 331 ∨ v 283 ∨ v 328 ∨ v 280 ∨ v 33 ∨ v 8 ∨ ¬ v 3 ∨ v 333 ∨ v 285 ∨ ¬ v 95 ∨ ¬ v 17 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b25 : v 25 := u8x4 (d17745 v h) b33 (neg2 b87) b328 b280 (neg2 b95) b1 (neg2 b58)
  have b26 : v 26 := u9x0 (d20887 v h) (neg2 b87) b333 b285 (neg2 b101) b331 b283 b411 b60
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d21315 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 136 ∨ ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u3x2 h.g8.c759 (neg2 b136) (neg2 b83)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d21316 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 339 ∨ v 291 ∨ ¬ v 86 ∨ ¬ v 68 ∨ v 19 ∨ ¬ v 17 ∨ v 340 ∨ v 292 ∨ v 444 ∨ v 443 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : ¬ v 83 := u5x0 (d21315 v h) (neg2 b136) (neg2 b68) (neg2 b17) (neg2 b18)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : v 289 := u10x7 (d18742 v h) (neg2 b86) b339 b444 b19 b292 b291 b340 b443 b337
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b42 : v 42 := u3x2 h.g8.c758 (neg2 b136) (neg2 b82)
  have b41 : v 41 := u3x2 h.g7.c620 (neg2 b68) (neg2 b82)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d21317 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 5 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b173 : ¬ v 173 := u9x0 (d21311 v h) (neg2 b5) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b17 : v 17 := u8x0 (d21307 v h) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b95 : v 95 := u6x1 (d21309 v h) b88 b81 b21 b60 (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b136 : ¬ v 136 := u12x0 (d21316 v h) b339 b291 (neg2 b86) (neg2 b68) b19 (neg2 b17) b340 b292 b444 b443 (neg2 b18)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u9x1 (d21301 v h) (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b8 : v 8 := u16x1 (d21313 v h) (neg2 b85) (neg2 b3) (neg2 b38) b79 b247 (neg2 b86) b4 (neg2 b5) (neg2 b17) b34 (neg2 b102) b612 (neg2 b6) b20 (neg2 b58)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b10 : ¬ v 10 := u9x6 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 b21 (neg2 b58)
  have b27 : v 27 := u8x7 (d18756 v h) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b18) b20 (neg2 b2) (neg2 b6)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b87 : ¬ v 87 := u8x1 (d17745 v h) b33 b328 b280 b25 (neg2 b95) b1 (neg2 b58)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b16 : ¬ v 16 := u11x0 (d20906 v h) (neg2 b5) (neg2 b86) (neg2 b94) (neg2 b27) (neg2 b17) (neg2 b3) (neg2 b102) (neg2 b6) b612 (neg2 b58)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u3x3 h.g31.c2742 (neg2 b546) (neg2 b365) b16

theorem d21318 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 3 ∨ ¬ v 85 ∨ v 59 ∨ v 4 ∨ ¬ v 5 ∨ v 34 ∨ ¬ v 102 ∨ v 612 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b323 : ¬ v 323 := u7x0 (d18341 v h) b4 b544 b60 (neg2 b85) b3 b543
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  have b48 : v 48 := u2x1 h.g24.c2144 (neg2 b409)
  exact u4x4 h.g3.c279 (neg2 b12) (neg2 b16) (neg2 b46) (neg2 b48)

theorem d21319 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b17 : v 17 := u8x0 (d21307 v h) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b34 : ¬ v 34 := u9x1 (d21301 v h) (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b173 : ¬ v 173 := u9x0 (d21311 v h) (neg2 b5) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b95 : v 95 := u6x1 (d21309 v h) b88 b81 b21 b60 (neg2 b18)
  have b193 : ¬ v 193 := u8x0 (d19100 v h) b20 b81 b222 (neg2 b2) (neg2 b18) b247 b9
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b79 : ¬ v 79 := u7x2 (d18758 v h) b292 b340 (neg2 b86) b339 b291 b19
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b136 : ¬ v 136 := u12x0 (d21316 v h) b339 b291 (neg2 b86) (neg2 b68) b19 (neg2 b17) b340 b292 b444 b443 (neg2 b18)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : ¬ v 3 := u9x0 (d21317 v h) (neg2 b5) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b8 : v 8 := u12x0 (d21318 v h) b3 (neg2 b85) b59 b4 (neg2 b5) b34 (neg2 b102) b612 (neg2 b6) (neg2 b58) b60
  have b10 : ¬ v 10 := u9x6 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 b21 (neg2 b58)
  have b12 : ¬ v 12 := u3x0 (d18668 v h) (neg2 b8) (neg2 b38)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  exact u6x6 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58) b60

theorem d21320 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b5 : ¬ v 5 := u8x0 (d21319 v h) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b17 : v 17 := u8x0 (d21307 v h) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b34 : ¬ v 34 := u9x1 (d21301 v h) (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b136 : v 136 := u10x1 (d18354 v h) (neg2 b88) b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b8 : v 8 := u13x1 (d21284 v h) (neg2 b3) b289 b337 (neg2 b173) (neg2 b17) (neg2 b102) b35 (neg2 b508) (neg2 b6) b21 b20 (neg2 b58)
  have b10 : v 10 := u13x1 (d21291 v h) (neg2 b3) b289 b337 (neg2 b173) (neg2 b17) (neg2 b102) b35 b81 (neg2 b6) b21 b444 b443
  exact u9x9 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b20 b612 (neg2 b10) b21 (neg2 b58)

theorem d21321 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b17 : v 17 := u8x0 (d21307 v h) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b5 : ¬ v 5 := u8x0 (d21319 v h) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b173 : ¬ v 173 := u8x0 (d21320 v h) b35 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b95 : v 95 := u6x1 (d21309 v h) b88 b81 b21 b60 (neg2 b18)
  have b19 : v 19 := u9x2 (d18265 v h) b35 (neg2 b95) (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b137 : ¬ v 137 := u10x1 (d21300 v h) (neg2 b95) b289 b337 (neg2 b86) (neg2 b102) b35 b444 b443 (neg2 b18)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  exact u2x2 h.g8.c752 (neg2 b136) b78

theorem d21322 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 173 ∨ ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b68 : ¬ v 68 := u14x2 (d21279 v h) b8 (neg2 b5) b95 (neg2 b173) (neg2 b17) (neg2 b102) b7 (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b3 : ¬ v 3 := u13x0 (d21278 v h) b8 (neg2 b5) b95 (neg2 b173) (neg2 b17) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  exact u3x3 (d18770 v h) b68 b69 b3

theorem d21323 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 173 ∨ ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b95 : v 95 := u10x0 (d21322 v h) (neg2 b173) (neg2 b5) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b88 : ¬ v 88 := u9x0 (d20853 v h) b325 b277 b327 b279 b328 b280 b33 (neg2 b58)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b85 : ¬ v 85 := u8x2 (d18329 v h) b16 b612 b4 b8 b34 (neg2 b102) (neg2 b58)
  have b248 : v 248 := u5x3 (d18776 v h) b9 b249 b247 (neg2 b58)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b78 : v 78 := u5x0 (d18849 v h) b157 b158 b34 b159
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b94 : v 94 := u15x0 (d21314 v h) b331 b283 b328 b280 b33 b8 (neg2 b3) b333 b285 (neg2 b95) (neg2 b17) b20 b60 (neg2 b18)
  have b10 : v 10 := u5x2 (d18782 v h) b252 b81 b254 b253
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d21324 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b69 : ¬ v 69 := u6x0 (d21273 v h) (neg2 b63) b21 b20 b60 (neg2 b18)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b95 : v 95 := u10x0 (d21322 v h) (neg2 b173) (neg2 b5) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b138 : ¬ v 138 := u3x0 h.g9.c771 (neg2 b95) b34
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b3 : ¬ v 3 := u10x0 (d21323 v h) (neg2 b173) (neg2 b5) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b85 : ¬ v 85 := u12x2 (d21318 v h) b8 b3 b59 b4 (neg2 b5) b34 (neg2 b102) b612 (neg2 b6) (neg2 b58) b60
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  exact u2x2 h.g9.c827 (neg2 b157) b85

theorem d21325 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 5 ∨ ¬ v 102 ∨ ¬ v 508 ∨ ¬ v 6 ∨ v 21 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : ¬ v 173 := u9x0 (d21324 v h) (neg2 b5) (neg2 b102) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b17 : v 17 := u9x1 (d20585 v h) b19 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b35 : v 35 := u7x0 (d21321 v h) (neg2 b508) (neg2 b6) b21 b20 b60 (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b88 : v 88 := u6x0 (d21309 v h) b95 b81 b21 b60 (neg2 b18)
  have b247 : v 247 := u7x1 (d21306 v h) b95 b257 b81 b21 b60 (neg2 b18)
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b10 : ¬ v 10 := u12x8 (d21021 v h) (neg2 b3) (neg2 b17) b8 (neg2 b6) (neg2 b102) b217 b20 (neg2 b508) b444 (neg2 b58) b443
  exact u8x8 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10

end Cached8101.AsymSevenEight
