import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup50

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d21825 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b68 : v 68 := u2x1 (d21824 v h) (neg2 b136)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  exact u3x3 h.g8.c754 (neg2 b136) (neg2 b58) b2

theorem d21826 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 327 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : v 327 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g19.c1694 (neg2 b327) (neg2 b93) b17

theorem d21827 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 279 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b279 : v 279 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g15.c1322 (neg2 b279) (neg2 b93) b17

theorem d21839 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b28 : v 28 := u2x1 (d18662 v h) (neg2 b580)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  exact u3x3 (d18646 v h) (neg2 b28) (neg2 b39) (neg2 b31)

theorem d21840 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 612 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b39 : ¬ v 39 := u2x1 (d21839 v h) (neg2 b580)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  exact u3x3 h.g39.c3443 (neg2 b612) (neg2 b65) b39

theorem d21842 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b552 : v 552 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b28 : v 28 := u2x1 (d18660 v h) (neg2 b552)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  exact u3x3 (d18647 v h) (neg2 b28) (neg2 b30) (neg2 b38)

theorem d21844 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b552 : v 552 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b38 : ¬ v 38 := u2x1 (d21842 v h) (neg2 b552)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  exact u3x3 h.g29.c2557 (neg2 b508) (neg2 b64) b38

theorem d21849 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b327 : v 327 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr z)
  have b69 : ¬ v 69 := u2x0 (d21826 v h) (neg2 b327)
  have b70 : ¬ v 70 := u2x0 (d21592 v h) (neg2 b327)
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21850 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b279 : v 279 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr z)
  have b69 : ¬ v 69 := u2x0 (d21827 v h) (neg2 b279)
  have b70 : ¬ v 70 := u2x0 (d21591 v h) (neg2 b279)
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21852 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b579 : v 579 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u3x3 h.g35.c3094 (neg2 b579) (neg2 b379) b29

theorem d21854 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b619 : v 619 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b376 : v 376 := u1x0 (d21821 v h) 
  exact u4x4 (d11461 v h) (neg2 b619) (neg2 b18) (neg2 b376) (neg2 b17)

theorem d21855 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b583 : v 583 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b376 : v 376 := u1x0 (d21821 v h) 
  exact u4x4 (d11533 v h) (neg2 b583) (neg2 b18) (neg2 b376) (neg2 b17)

theorem d21856 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 587 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b587 : v 587 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b376 : v 376 := u1x0 (d21821 v h) 
  exact u4x4 (d11530 v h) (neg2 b587) (neg2 b18) (neg2 b376) (neg2 b17)

theorem d21857 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d10447 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d18220 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  exact u5x5 (d11500 v h) (neg2 b94) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)

theorem d21862 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr z)
  have b94 : ¬ v 94 := u2x1 (d21857 v h) (neg2 b70)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  exact u3x3 (d19924 v h) b29 b208 b207

theorem d21872 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b571 : v 571 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr z)
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b4 : v 4 := u3x2 h.g34.c3009 (neg2 b571) (neg2 b376)
  have b70 : ¬ v 70 := u2x0 (d21786 v h) (neg2 b4)
  have b58 : ¬ v 58 := u2x1 h.g34.c3001 (neg2 b571)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21881 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b543 : v 543 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr z)
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b4 : v 4 := u3x2 h.g31.c2712 (neg2 b543) (neg2 b376)
  have b70 : ¬ v 70 := u2x0 (d21786 v h) (neg2 b4)
  have b58 : ¬ v 58 := u2x1 h.g31.c2704 (neg2 b543)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21890 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr z)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d21573 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21898 (v : Nat → Prop) (h : Inputs v) : ¬ v 619 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b619 : v 619 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr z)
  have b70 : ¬ v 70 := u2x0 (d21854 v h) (neg2 b619)
  have b58 : ¬ v 58 := u2x1 h.g39.c3504 (neg2 b619)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21907 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b587 : v 587 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr z)
  have b70 : ¬ v 70 := u2x0 (d21856 v h) (neg2 b587)
  have b58 : ¬ v 58 := u2x1 h.g36.c3165 (neg2 b587)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21916 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b583 : v 583 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr z)
  have b70 : ¬ v 70 := u2x0 (d21855 v h) (neg2 b583)
  have b58 : ¬ v 58 := u2x1 h.g35.c3124 (neg2 b583)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u3x3 (d18806 v h) b68 b69 b70

theorem d21917 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b583 : v 583 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : v 69 := u2x1 (d21916 v h) (neg2 b583)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g35.c3124 (neg2 b583)
  exact u3x3 (d21272 v h) b58 b60 (neg2 b18)

theorem d21929 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 25 ∨ ¬ v 95 ∨ v 94 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 1 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  exact u8x8 (d20236 v h) b33 b279 b327 b25 (neg2 b87) (neg2 b102) b1 (neg2 b58)

theorem d21930 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 20 ∨ v 60 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b17 : v 17 := u4x0 (d21437 v h) b20 b60 (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b5 : ¬ v 5 := u5x0 (d21503 v h) (neg2 b6) b20 b60 (neg2 b18)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b95 : v 95 := u7x0 (d21509 v h) b94 (neg2 b3) (neg2 b6) b20 b60 (neg2 b18)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b35 : ¬ v 35 := u10x0 (d21929 v h) b25 (neg2 b95) b94 (neg2 b3) (neg2 b6) b1 (neg2 b17) b20 (neg2 b58)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b86 : ¬ v 86 := u10x1 (d18741 v h) b339 b289 b337 (neg2 b102) b35 b443 b19 b444 b291
  have b172 : v 172 := u2x0 (d18831 v h) b173
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d21944 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 426 ∨ ¬ v 444 ∨ ¬ v 40 ∨ ¬ v 317 ∨ ¬ v 68 ∨ ¬ v 323 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u8x7 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b17) (neg2 b68)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b16 : ¬ v 16 := u3x0 (d18728 v h) (neg2 b8) (neg2 b40)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  exact u3x3 h.g24.c2189 (neg2 b413) (neg2 b317) b16

theorem d21945 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 444 ∨ ¬ v 68 ∨ ¬ v 323 ∨ ¬ v 299 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  exact u7x7 (d16503 v h) (neg2 b299) b578 b550 b576 b548 b21 (neg2 b68)

theorem d21947 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 17 ∨ ¬ v 444 ∨ ¬ v 68 ∨ ¬ v 509 ∨ ¬ v 323 ∨ ¬ v 378 ∨ v 619 ∨ ¬ v 20 ∨ ¬ v 104 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b620 : ¬ v 620 := u2x0 (d18700 v h) b52
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  exact u11x11 (d21944 v h) (neg2 b17) b426 (neg2 b444) (neg2 b40) (neg2 b317) (neg2 b68) (neg2 b323) (neg2 b378) (neg2 b20) b21 b63

theorem d21948 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 104 ∨ ¬ v 299 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b17 : v 17 := u6x0 (d21945 v h) (neg2 b444) (neg2 b68) (neg2 b323) (neg2 b299) b21
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b52 : v 52 := u12x0 (d21947 v h) (neg2 b17) (neg2 b444) (neg2 b68) (neg2 b509) (neg2 b323) (neg2 b378) b619 (neg2 b20) (neg2 b104) b21 b63
  have b37 : ¬ v 37 := u3x1 (d18672 v h) (neg2 b53) (neg2 b52)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b51 : ¬ v 51 := u3x0 (d18675 v h) (neg2 b52) (neg2 b35)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b56 : ¬ v 56 := u3x0 (d18727 v h) (neg2 b52) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  exact u5x5 (d9726 v h) b59 (neg2 b382) b409 b410 b15

theorem d21949 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 104 ∨ ¬ v 299 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b444 : ¬ v 444 := u8x0 (d21948 v h) (neg2 b68) (neg2 b58) (neg2 b20) (neg2 b104) (neg2 b299) b21 b63
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b17 : v 17 := u5x1 (d21072 v h) (neg2 b299) b21 b444 (neg2 b58)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u8x4 (d19287 v h) b63 b21 (neg2 b376) b443 (neg2 b20) b444 (neg2 b17)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b576 : v 576 := u13x11 (d19273 v h) (neg2 b299) (neg2 b375) b33 b21 (neg2 b20) (neg2 b381) (neg2 b93) b443 b508 b575 b59 b444
  have b10 : ¬ v 10 := u5x4 (d18059 v h) (neg2 b104) (neg2 b8) b208 b207
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  exact u6x6 (d20470 v h) b3 (neg2 b576) b60 b444 b18 b10

theorem d21950 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 68 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 299 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b17 : v 17 := u5x1 (d21072 v h) (neg2 b299) b21 b444 (neg2 b58)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b18 : ¬ v 18 := u8x4 (d19287 v h) b63 b21 (neg2 b376) b443 (neg2 b20) b444 (neg2 b17)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  exact u2x2 (d9095 v h) (neg2 b70) b18

theorem d21951 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 104 ∨ ¬ v 299 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b568 : ¬ v 568 := u2x0 h.g34.c2975 (neg2 b58)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b68 : ¬ v 68 := u7x0 (d21949 v h) (neg2 b58) (neg2 b20) (neg2 b104) (neg2 b299) b21 b63
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b444 : v 444 := u7x0 (d21950 v h) b68 (neg2 b58) (neg2 b20) (neg2 b299) b21 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b17 : v 17 := u3x2 h.g35.c3074 (neg2 b578) (neg2 b323)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b1 : ¬ v 1 := u2x1 (d21573 v h) (neg2 b70)
  exact u6x6 (d21216 v h) (neg2 b323) b568 b33 (neg2 b91) b1 b508

theorem d21952 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 347 ∨ v 68 ∨ ¬ v 20 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b34 : v 34 := u8x4 (d13465 v h) b63 b518 b514 b33 (neg2 b17) (neg2 b18) (neg2 b376)
  exact u3x3 (d18683 v h) (neg2 b34) (neg2 b20) (neg2 b18)

theorem d21953 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 68 ∨ ¬ v 20 ∨ ¬ v 299 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b17 : ¬ v 17 := u5x0 (d21952 v h) b347 b68 (neg2 b20) b63
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d21954 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 104 ∨ ¬ v 299 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b58 : ¬ v 58 := u6x0 (d21951 v h) (neg2 b20) (neg2 b104) (neg2 b299) b21 b63
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b444 : ¬ v 444 := u6x0 (d21953 v h) b68 (neg2 b20) (neg2 b299) b21 b63
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b17 : ¬ v 17 := u5x0 (d21952 v h) b347 b68 (neg2 b20) b63
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b59 : v 59 := u5x0 (d9720 v h) (neg2 b379) b9 b397 b398
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b10 : v 10 := u8x0 (d15055 v h) b576 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d21955 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 373 ∨ v 17 ∨ v 444 ∨ v 21 ∨ ¬ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d21956 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 20 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b70 : ¬ v 70 := u2x0 (d21650 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b10 : v 10 := u9x1 (d15140 v h) b508 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b299 : ¬ v 299 := u6x0 (d21955 v h) b373 b17 b444 b21 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d21957 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 70 ∨ ¬ v 58 ∨ v 444 ∨ v 21 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b299 : ¬ v 299 := u5x0 (d21072 v h) b17 b21 b444 (neg2 b58)
  have b59 : v 59 := u7x2 (d21073 v h) b17 b508 b21 b444 (neg2 b58) b443
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  exact u6x6 (d18915 v h) (neg2 b347) b352 (neg2 b84) b349 b9 b351

theorem d21958 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 19 ∨ ¬ v 58 ∨ v 576 ∨ v 548 ∨ v 444 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b305 : ¬ v 305 := u4x0 (d17478 v h) (neg2 b374) (neg2 b19) (neg2 b445)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b86 : ¬ v 86 := u5x1 (d10143 v h) b305 b548 b547 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d21959 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 375 ∨ ¬ v 299 ∨ ¬ v 19 ∨ v 576 ∨ v 444 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u3x3 h.g23.c2070 (neg2 b375) (neg2 b359) b13

theorem d21960 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b58 : v 58 := u4x0 (d21956 v h) b20 b21 b63
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b347 : ¬ v 347 := u7x0 (d21958 v h) (neg2 b19) (neg2 b58) b576 b548 b444 b21
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b93 : ¬ v 93 := u7x0 (d21959 v h) (neg2 b375) (neg2 b299) (neg2 b19) b576 b444 b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b22 : ¬ v 22 := u4x2 (d8200 v h) (neg2 b550) (neg2 b375) (neg2 b335)
  exact u5x5 (d10347 v h) b22 (neg2 b353) b445 b443 b444

theorem d21961 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 509 ∨ v 444 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u3x0 (d21960 v h) b21 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b68 : v 68 := u7x1 (d21950 v h) b444 (neg2 b58) (neg2 b20) (neg2 b299) b21 b63
  have b17 : v 17 := u5x1 (d21072 v h) (neg2 b299) b21 b444 (neg2 b58)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u8x4 (d19287 v h) b63 b21 (neg2 b376) b443 (neg2 b20) b444 (neg2 b17)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b576 : v 576 := u13x11 (d19273 v h) (neg2 b299) (neg2 b375) b33 b21 (neg2 b20) (neg2 b381) (neg2 b93) b443 b508 b575 b59 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b10 : v 10 := u6x5 (d20470 v h) b3 (neg2 b576) b60 b444 b18
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b4 : v 4 := u6x1 (d10140 v h) (neg2 b281) b546 b544 b543 (neg2 b85)
  exact u3x3 (d18685 v h) (neg2 b4) (neg2 b34) (neg2 b8)

theorem d21962 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 444 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b20 : v 20 := u3x0 (d21960 v h) b21 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b104 : ¬ v 104 := u5x1 (d21954 v h) (neg2 b20) (neg2 b299) b21 b63
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b58 : ¬ v 58 := u5x0 (d21961 v h) (neg2 b509) b444 b21 b63
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b17 : ¬ v 17 := u5x0 (d21952 v h) b347 b68 (neg2 b20) b63
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u6x3 (d10353 v h) b445 b443 b444 (neg2 b509) (neg2 b173)
  have b373 : v 373 := u6x1 (d21955 v h) (neg2 b299) b17 b444 b21 (neg2 b379)
  have b69 : v 69 := u3x0 (d18910 v h) b68 b17
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b10 : v 10 := u9x1 (d15140 v h) b508 b21 b304 b352 b576 b507 b18 (neg2 b69)
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d21963 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 68 ∨ ¬ v 347 ∨ v 444 ∨ ¬ v 20 ∨ v 21 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b100 : ¬ v 100 := u3x0 (d21551 v h) b21 (neg2 b93)
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b70 : ¬ v 70 := u2x0 (d21650 v h) (neg2 b19)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b39 : ¬ v 39 := u3x0 (d18674 v h) (neg2 b23) (neg2 b20)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : ¬ v 86 := u2x1 (d21616 v h) (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b349 : v 349 := u6x3 (d18915 v h) (neg2 b347) b352 (neg2 b84) b9 b351
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b79 : v 79 := u5x4 (d18904 v h) b193 b35 b194 b192
  exact u3x3 h.g21.c1860 (neg2 b349) (neg2 b79) b21

theorem d21964 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 576 ∨ ¬ v 445 ∨ v 398 ∨ ¬ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b59 : ¬ v 59 := u3x1 h.g35.c3058 (neg2 b576) b17
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  exact u5x5 (d9720 v h) b59 (neg2 b379) b9 b397 b398

theorem d21965 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 444 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u4x0 (d21962 v h) b444 b21 b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b20 : v 20 := u3x0 (d21960 v h) b21 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b576 : v 576 := u7x0 (d21963 v h) b68 (neg2 b347) b444 (neg2 b20) b21 b508
  have b17 : v 17 := u5x0 (d21964 v h) (neg2 b576) (neg2 b445) b398 (neg2 b379)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b18 : ¬ v 18 := u8x4 (d19287 v h) b63 b21 (neg2 b376) b443 (neg2 b20) b444 (neg2 b17)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  exact u2x2 (d9095 v h) (neg2 b70) b18

theorem d21966 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b20 : v 20 := u3x0 (d21960 v h) b21 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b509 : ¬ v 509 := u4x0 (d21962 v h) b444 b21 b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b68 : v 68 := u4x0 (d21965 v h) b444 b21 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b17 : v 17 := u7x0 (d21073 v h) b508 b59 b21 b444 (neg2 b58) b443
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u8x4 (d19287 v h) b63 b21 (neg2 b376) b443 (neg2 b20) b444 (neg2 b17)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b323 : ¬ v 323 := u4x2 (d16199 v h) b33 (neg2 b275) b508
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b52 : ¬ v 52 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b564 : ¬ v 564 := u2x0 (d18696 v h) b52
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b136 : ¬ v 136 := u2x0 (d21823 v h) b3
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b104 : ¬ v 104 := u4x1 (d18964 v h) b52 b208 b207
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b90 : v 90 := u5x0 (d18820 v h) (neg2 b347) b352 b351 b349
  have b10 : v 10 := u6x5 (d18792 v h) (neg2 b347) (neg2 b85) b351 b349 b352
  have b305 : v 305 := u4x0 (d10175 v h) (neg2 b90) b564 b563
  have b44 : ¬ v 44 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b45)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : ¬ v 7 := u4x0 h.g0.c48 (neg2 b11) (neg2 b20) (neg2 b22)
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d21969 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 578 ∨ v 398 ∨ ¬ v 93 ∨ ¬ v 444 ∨ ¬ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d21970 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b444 : v 444 := u3x0 (d21966 v h) b21 b63
  have b20 : v 20 := u3x0 (d21960 v h) b21 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b299 : ¬ v 299 := u6x3 (d21953 v h) (neg2 b444) b68 (neg2 b20) b21 b63
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b17 : v 17 := u6x0 (d21969 v h) b578 b398 (neg2 b93) (neg2 b444) (neg2 b379)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  exact u7x7 (d13734 v h) b299 b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)

theorem d21971 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b68 : v 68 := u3x0 (d21970 v h) b21 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b444 : v 444 := u3x0 (d21966 v h) b21 b63
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x0 (d21960 v h) b21 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b299 : ¬ v 299 := u5x3 (d17589 v h) (neg2 b347) (neg2 b68) b21 (neg2 b444)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b17 : v 17 := u7x0 (d15522 v h) b550 b578 (neg2 b275) b576 b548 (neg2 b68)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u8x7 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b17) (neg2 b68)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b281 : ¬ v 281 := u8x0 (d15771 v h) b576 b548 b578 b550 (neg2 b68) (neg2 b376) b18
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b52 : ¬ v 52 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  exact u15x15 (d15590 v h) (neg2 b20) b614 (neg2 b374) b509 (neg2 b8) (neg2 b444) b525 b411 (neg2 b378) b60 b508 (neg2 b10) b33 b18 b69

theorem d21972 (v : Nat → Prop) (h : Inputs v) : v 578 ∨ v 18 ∨ ¬ v 375 ∨ ¬ v 299 ∨ ¬ v 68 ∨ v 548 ∨ v 576 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : ¬ v 578 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b93 : ¬ v 93 := u6x5 (d10206 v h) b21 (neg2 b299) b576 b578 b575
  have b550 : v 550 := u7x2 (d16503 v h) (neg2 b299) b578 b576 b548 b21 (neg2 b68)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b329 : ¬ v 329 := u3x1 h.g32.c2778 (neg2 b550) b18
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  exact u3x3 (d21534 v h) b136 b18 (neg2 b86)

theorem d21973 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b20 : v 20 := u3x0 (d21960 v h) b21 b63
  have b444 : v 444 := u3x0 (d21966 v h) b21 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b68 : v 68 := u3x0 (d21970 v h) b21 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b347 : ¬ v 347 := u3x0 (d21971 v h) b21 b63
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b17 : v 17 := u6x0 (d21945 v h) (neg2 b444) (neg2 b68) (neg2 b323) (neg2 b299) b21
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u8x7 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b17) (neg2 b68)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b578 : v 578 := u8x0 (d21972 v h) b18 (neg2 b375) (neg2 b299) (neg2 b68) b548 b576 b21
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b37 : ¬ v 37 := u3x0 (d18731 v h) (neg2 b8) (neg2 b10)
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b4 : ¬ v 4 := u3x0 (d18685 v h) (neg2 b34) (neg2 b8)
  have b6 : ¬ v 6 := u3x2 (d18657 v h) (neg2 b35) (neg2 b8)
  have b544 : v 544 := u7x5 (d19470 v h) (neg2 b323) b3 b18 b60 (neg2 b68) b4
  exact u3x3 h.g31.c2722 (neg2 b544) (neg2 b61) b6

theorem d21974 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b18 : ¬ v 18 := u9x1 (d17613 v h) (neg2 b53) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b44 : ¬ v 44 := u11x0 (d17564 v h) b18 b418 (neg2 b68) (neg2 b17) (neg2 b21) b429 (neg2 b379) (neg2 b376) (neg2 b378) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d21975 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 444 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b509 : ¬ v 509 := u6x0 (d21974 v h) (neg2 b68) (neg2 b444) (neg2 b578) (neg2 b17) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b18 : ¬ v 18 := u6x5 (d16256 v h) b323 (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  exact u9x9 (d18380 v h) b329 (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)

theorem d21976 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b68 : ¬ v 68 := u5x0 (d21975 v h) (neg2 b444) (neg2 b578) (neg2 b17) b63
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b8 : ¬ v 8 := u3x1 (d16358 v h) (neg2 b70) (neg2 b20)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  exact u4x4 (d18830 v h) b414 b413 b411 b8

theorem d21977 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 18 ∨ ¬ v 379 ∨ v 1 ∨ v 10 ∨ v 4 ∨ ¬ v 91 ∨ ¬ v 17 ∨ ¬ v 92 ∨ v 508 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : v 33 := u12x4 (d21250 v h) (neg2 b379) (neg2 b92) b4 b1 b10 (neg2 b91) (neg2 b17) (neg2 b20) b508 b60 (neg2 b18)
  exact u3x3 (d18721 v h) (neg2 b33) (neg2 b17) (neg2 b20)

theorem d21978 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b70 : v 70 := u3x2 (d18806 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b1 : ¬ v 1 := u2x1 (d21573 v h) (neg2 b70)
  have b4 : ¬ v 4 := u2x1 (d21786 v h) (neg2 b70)
  have b29 : v 29 := u2x1 (d21862 v h) (neg2 b70)
  have b10 : ¬ v 10 := u3x1 (d16353 v h) (neg2 b70) (neg2 b21)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b20 : v 20 := u4x1 (d21474 v h) b68 b60 (neg2 b18)
  exact u11x11 (d21977 v h) b60 (neg2 b18) (neg2 b379) b1 b10 b4 (neg2 b91) (neg2 b17) (neg2 b92) b508 (neg2 b20)

theorem d21979 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  exact u5x5 (d10590 v h) b9 b375 b373 (neg2 b299) (neg2 b379)

theorem d21980 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 10 ∨ v 426 ∨ v 414 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b18 : ¬ v 18 := u4x0 (d21979 v h) (neg2 b20) (neg2 b17) b63
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b3 : v 3 := u6x0 (d17363 v h) (neg2 b275) b138 b546 b414 b411
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  exact u4x4 (d18768 v h) b425 b426 (neg2 b378) b8

theorem d21981 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 430 ∨ v 426 ∨ v 414 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inl z))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b18 : ¬ v 18 := u4x0 (d21979 v h) (neg2 b20) (neg2 b17) b63
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b347 : ¬ v 347 := u7x0 (d21980 v h) b10 b426 b414 (neg2 b20) (neg2 b17) b63
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b60 : v 60 := u5x0 (d9912 v h) (neg2 b379) b10 b430 b429
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b8 : v 8 := u4x3 (d18830 v h) b414 b413 b411
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b544 : v 544 := u6x3 (d10139 v h) b10 (neg2 b299) b546 b543 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d21982 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b444 : ¬ v 444 := u4x0 (d21976 v h) (neg2 b578) (neg2 b17) b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b18 : ¬ v 18 := u4x0 (d21979 v h) (neg2 b20) (neg2 b17) b63
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b10 : v 10 := u7x0 (d21981 v h) b430 b426 b414 (neg2 b20) (neg2 b17) b63
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b413 : v 413 := u4x1 (d18830 v h) b414 b411 b8
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  have b60 : v 60 := u7x2 (d18327 v h) b329 (neg2 b17) b8 b3 (neg2 b20) (neg2 b378)
  have b374 : ¬ v 374 := u8x1 (d17316 v h) b3 (neg2 b58) b18 b8 (neg2 b20) (neg2 b378) b444
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b19 : v 19 := u8x3 (d20805 v h) (neg2 b281) b548 b576 b18 (neg2 b68) b444 b443
  have b43 : ¬ v 43 := u4x2 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b44)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  exact u5x5 (d9980 v h) b63 (neg2 b377) b35 b522 b521

theorem d21983 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 281 ∨ ¬ v 375 ∨ v 576 ∨ v 548 ∨ v 444 ∨ ¬ v 359 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b19 : v 19 := u8x3 (d20805 v h) (neg2 b281) b548 b576 b18 (neg2 b68) b444 b443
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d21985 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 3 ∨ ¬ v 10 ∨ ¬ v 53 ∨ ¬ v 375 ∨ v 576 ∨ v 548 ∨ v 444 ∨ ¬ v 359 ∨ ¬ v 68 ∨ v 543 ∨ v 571 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b574 : ¬ v 574 := u3x0 h.g34.c3033 (neg2 b323) b3
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b572 : ¬ v 572 := u2x0 (d18697 v h) b8
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b413 : v 413 := u4x1 (d18830 v h) b414 b411 b8
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b18 : v 18 := u8x0 (d21983 v h) (neg2 b281) (neg2 b375) b576 b548 b444 (neg2 b359) (neg2 b68)
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b85 : ¬ v 85 := u6x5 (d10140 v h) (neg2 b281) b4 b546 b544 b543
  have b92 : ¬ v 92 := u6x5 (d10197 v h) (neg2 b281) b4 b574 b572 b571
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b60 : v 60 := u10x1 (d17338 v h) b3 b4 b50 (neg2 b68) (neg2 b323) b571 b543 b544 b572
  exact u3x3 (d10456 v h) (neg2 b60) b137 b138

theorem d21986 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 53 ∨ ¬ v 375 ∨ ¬ v 509 ∨ v 20 ∨ v 444 ∨ ¬ v 359 ∨ ¬ v 68 ∨ ¬ v 17 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b571 : ¬ v 571 := u2x0 (d21872 v h) b69
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b136 : ¬ v 136 := u2x0 (d21823 v h) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b8 : v 8 := u13x0 (d21985 v h) b3 (neg2 b10) (neg2 b53) (neg2 b375) b576 b548 b444 (neg2 b359) (neg2 b68) b543 b571 (neg2 b21)
  have b52 : ¬ v 52 := u4x2 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b53)
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b6 : ¬ v 6 := u3x2 (d18657 v h) (neg2 b35) (neg2 b8)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b544 : v 544 := u6x3 (d10141 v h) b6 (neg2 b287) b546 b543 (neg2 b85)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d21987 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 414 ∨ ¬ v 60 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d21988 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 60 ∨ v 444 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b18 : v 18 := u3x1 (d18909 v h) b137 b136
  have b138 : v 138 := u3x2 (d10456 v h) (neg2 b60) b137
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  exact u4x4 (d18765 v h) (neg2 b173) (neg2 b208) b443 b444

theorem d21989 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 8 ∨ ¬ v 323 ∨ v 514 ∨ ¬ v 359 ∨ ¬ v 381 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b534 : ¬ v 534 := u2x0 h.g30.c2639 (neg2 b359)
  have b14 : v 14 := u3x2 h.g31.c2741 (neg2 b546) (neg2 b359)
  have b3 : v 3 := u3x2 h.g31.c2736 (neg2 b546) (neg2 b323)
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b533 : v 533 := u5x4 (d9992 v h) b63 (neg2 b381) b39 b534
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d21990 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 60 ∨ v 413 ∨ ¬ v 323 ∨ ¬ v 578 ∨ v 411 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b414 : v 414 := u5x1 (d21987 v h) (neg2 b544) (neg2 b60) b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b18 : v 18 := u3x2 h.g35.c3075 (neg2 b578) (neg2 b329)
  exact u4x4 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b17) (neg2 b18)

theorem d21991 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ v 413 ∨ ¬ v 375 ∨ v 514 ∨ ¬ v 359 ∨ ¬ v 58 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b14 : v 14 := u3x2 h.g31.c2741 (neg2 b546) (neg2 b359)
  have b8 : ¬ v 8 := u7x1 (d21989 v h) (neg2 b546) (neg2 b323) b514 (neg2 b359) (neg2 b381) b63
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b12 : ¬ v 12 := u4x2 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b14)
  have b414 : v 414 := u4x0 (d18830 v h) b413 b411 b8
  exact u3x3 h.g25.c2195 (neg2 b414) (neg2 b353) b12

theorem d21992 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 347 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b444 : ¬ v 444 := u4x0 (d21976 v h) (neg2 b578) (neg2 b17) b63
  have b20 : ¬ v 20 := u4x0 (d21982 v h) (neg2 b578) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b10 : ¬ v 10 := u10x0 (d21986 v h) (neg2 b53) (neg2 b375) (neg2 b509) b20 b444 (neg2 b359) (neg2 b68) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b8 : v 8 := u2x1 (d18698 v h) (neg2 b544)
  have b60 : ¬ v 60 := u7x1 (d21990 v h) (neg2 b544) b413 (neg2 b323) (neg2 b578) b411 (neg2 b17)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  have b335 : ¬ v 335 := u5x0 (d10618 v h) (neg2 b14) (neg2 b13) (neg2 b414) (neg2 b375)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  exact u4x4 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41) (neg2 b44)

theorem d21993 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b20 : ¬ v 20 := u4x0 (d21982 v h) (neg2 b578) (neg2 b17) b63
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u4x0 (d21976 v h) (neg2 b578) (neg2 b17) b63
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b10 : ¬ v 10 := u10x0 (d21986 v h) (neg2 b53) (neg2 b375) (neg2 b509) b20 b444 (neg2 b359) (neg2 b68) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b546 : ¬ v 546 := u7x0 (d21991 v h) b413 (neg2 b375) b514 (neg2 b359) (neg2 b58) b63
  have b544 : ¬ v 544 := u5x0 (d21992 v h) b347 (neg2 b578) (neg2 b17) b63
  have b85 : ¬ v 85 := u6x5 (d10139 v h) b10 (neg2 b299) b546 b544 b543
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b60 : ¬ v 60 := u4x1 (d21988 v h) b137 b444 (neg2 b21)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  have b335 : ¬ v 335 := u5x0 (d10618 v h) (neg2 b14) (neg2 b13) (neg2 b414) (neg2 b375)
  have b18 : v 18 := u3x2 h.g35.c3075 (neg2 b578) (neg2 b329)
  have b614 : ¬ v 614 := u5x0 (d16185 v h) (neg2 b323) (neg2 b17) (neg2 b329) (neg2 b18)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  have b86 : ¬ v 86 := u6x3 (d17441 v h) b550 (neg2 b445) (neg2 b509) b547 b548
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b612 : v 612 := u6x5 (d17483 v h) b614 (neg2 b509) (neg2 b21) (neg2 b445) (neg2 b102)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b580 : ¬ v 580 := u2x0 (d21840 v h) (neg2 b612)
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b6 : ¬ v 6 := u6x2 (d21930 v h) b94 (neg2 b3) b20 b60 (neg2 b18)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b608 : v 608 := u10x6 (d21448 v h) b6 b10 (neg2 b101) b25 b26 (neg2 b29) b444 (neg2 b58) b60
  have b473 : v 473 := u5x3 (d9949 v h) (neg2 b66) (neg2 b382) b24 b474
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  exact u4x4 h.g5.c470 (neg2 b28) (neg2 b32) (neg2 b44) (neg2 b48)

theorem d21994 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 281 ∨ ¬ v 413 ∨ ¬ v 2 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b347 : v 347 := u4x0 (d21993 v h) (neg2 b578) (neg2 b17) b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b444 : ¬ v 444 := u4x0 (d21976 v h) (neg2 b578) (neg2 b17) b63
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b18 : v 18 := u3x2 h.g26.c2310 (neg2 b445) (neg2 b281)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  exact u12x12 (d16430 v h) (neg2 b33) b517 b521 (neg2 b377) b63 (neg2 b6) (neg2 b2) (neg2 b5) (neg2 b17) (neg2 b3) (neg2 b376) (neg2 b18)

theorem d21995 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 394 ∨ ¬ v 2 ∨ ¬ v 39 ∨ v 406 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  exact u3x3 (d18680 v h) (neg2 b47) (neg2 b44) (neg2 b39)

theorem d21996 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 137 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b444 : ¬ v 444 := u4x0 (d21976 v h) (neg2 b578) (neg2 b17) b63
  have b60 : ¬ v 60 := u4x1 (d21988 v h) b137 b444 (neg2 b21)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b347 : v 347 := u4x0 (d21993 v h) (neg2 b578) (neg2 b17) b63
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b20 : ¬ v 20 := u4x0 (d21982 v h) (neg2 b578) (neg2 b17) b63
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b2 : v 2 := u5x3 (d21127 v h) b10 b508 (neg2 b58) b60
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b33 : ¬ v 33 := u7x0 (d21994 v h) (neg2 b281) (neg2 b413) (neg2 b2) (neg2 b578) (neg2 b17) b63
  have b323 : ¬ v 323 := u4x2 (d16199 v h) b33 (neg2 b275) b508
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b34 : ¬ v 34 := u6x0 (d21995 v h) b394 (neg2 b2) (neg2 b39) b406 (neg2 b68)
  have b18 : ¬ v 18 := u7x4 (d13734 v h) b299 b33 b34 b63 (neg2 b17) (neg2 b376)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b19 : v 19 := u8x3 (d20805 v h) (neg2 b281) b548 b576 b18 (neg2 b68) b444 b443
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  exact u9x9 (d14587 v h) (neg2 b21) (neg2 b19) (neg2 b78) b18 b444 (neg2 b3) b6 (neg2 b17) b60

theorem d21997 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b347 : v 347 := u4x0 (d21993 v h) (neg2 b578) (neg2 b17) b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b444 : ¬ v 444 := u4x0 (d21976 v h) (neg2 b578) (neg2 b17) b63
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b60 : ¬ v 60 := u4x1 (d21988 v h) b137 b444 (neg2 b21)
  have b10 : v 10 := u5x0 (d21996 v h) b137 (neg2 b578) (neg2 b17) b63
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b136 : ¬ v 136 := u2x0 (d21823 v h) b3
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21) (neg2 b23)

theorem d21998 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 413 ∨ v 3 ∨ v 417 ∨ v 509 ∨ ¬ v 578 ∨ ¬ v 68 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b34 : v 34 := u5x0 (d10126 v h) (neg2 b329) b509 b508 b507
  have b18 : v 18 := u3x2 h.g35.c3075 (neg2 b578) (neg2 b329)
  have b2 : ¬ v 2 := u6x2 (d21995 v h) (neg2 b34) b394 (neg2 b39) b406 (neg2 b68)
  exact u3x3 (d21137 v h) b2 b60 (neg2 b18)

theorem d21999 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ v 580 ∨ ¬ v 275 ∨ ¬ v 347 ∨ v 207 ∨ ¬ v 17 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  exact u5x5 (d10483 v h) b25 (neg2 b275) b582 (neg2 b94) b580

theorem d22000 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b347 : v 347 := u4x0 (d21993 v h) (neg2 b578) (neg2 b17) b63
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b580 : ¬ v 580 := u2x0 (d21839 v h) (neg2 b39)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b444 : ¬ v 444 := u4x0 (d21976 v h) (neg2 b578) (neg2 b17) b63
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b60 : v 60 := u8x0 (d21998 v h) b413 b3 b417 b509 (neg2 b578) (neg2 b68) b508
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b18 : ¬ v 18 := u8x0 (d21999 v h) (neg2 b26) b580 (neg2 b275) (neg2 b347) b207 (neg2 b17) (neg2 b21)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b8 : v 8 := u4x3 (d18830 v h) b414 b413 b411
  have b546 : v 546 := u6x3 (d17363 v h) b3 (neg2 b275) b138 b414 b411
  have b14 : ¬ v 14 := u3x1 (d18678 v h) (neg2 b39) (neg2 b8)
  exact u3x3 h.g31.c2741 (neg2 b546) (neg2 b359) b14

theorem d22001 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 137 ∨ v 277 ∨ v 580 ∨ ¬ v 45 ∨ ¬ v 275 ∨ ¬ v 347 ∨ v 444 ∨ ¬ v 578 ∨ ¬ v 17 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b18 : ¬ v 18 := u8x0 (d21999 v h) (neg2 b26) b580 (neg2 b275) (neg2 b347) b207 (neg2 b17) (neg2 b21)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b279 : v 279 := u5x3 (d18882 v h) b89 (neg2 b275) b277 b280
  have b454 : v 454 := u5x4 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b335 : v 335 := u2x1 h.g26.c2342 (neg2 b454)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  exact u4x4 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d22002 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b406 : ¬ v 406 := u2x0 h.g24.c2135 (neg2 b359)
  have b444 : ¬ v 444 := u4x0 (d21976 v h) (neg2 b578) (neg2 b17) b63
  have b20 : ¬ v 20 := u4x0 (d21982 v h) (neg2 b578) (neg2 b17) b63
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b347 : v 347 := u4x0 (d21993 v h) (neg2 b578) (neg2 b17) b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b580 : ¬ v 580 := u2x0 (d21839 v h) (neg2 b39)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b137 : v 137 := u4x0 (d21997 v h) (neg2 b578) (neg2 b17) b63
  have b3 : v 3 := u4x0 (d22000 v h) (neg2 b578) (neg2 b17) b63
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b60 : ¬ v 60 := u11x0 (d22001 v h) (neg2 b137) b277 b580 (neg2 b45) (neg2 b275) (neg2 b347) b444 (neg2 b578) (neg2 b17) (neg2 b21)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b2 : v 2 := u5x3 (d21127 v h) b10 b508 (neg2 b58) b60
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b33 : ¬ v 33 := u7x0 (d21994 v h) (neg2 b281) (neg2 b413) (neg2 b2) (neg2 b578) (neg2 b17) b63
  have b323 : ¬ v 323 := u4x2 (d16199 v h) b33 (neg2 b275) b508
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b34 : ¬ v 34 := u6x0 (d21995 v h) b394 (neg2 b2) (neg2 b39) b406 (neg2 b68)
  have b18 : ¬ v 18 := u7x4 (d13734 v h) b299 b33 b34 b63 (neg2 b17) (neg2 b376)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b19 : v 19 := u8x3 (d20805 v h) (neg2 b281) b548 b576 b18 (neg2 b68) b444 b443
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b43 : ¬ v 43 := u4x2 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b45)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d22003 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 137 ∨ v 444 ∨ v 277 ∨ ¬ v 45 ∨ v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b43 : ¬ v 43 := u4x2 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b45)
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b3 : v 3 := u6x4 (d18788 v h) (neg2 b275) b277 b280 b279 (neg2 b85)
  have b89 : v 89 := u5x0 (d18882 v h) (neg2 b275) b277 b279 b280
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b42 : v 42 := u3x2 h.g8.c765 (neg2 b137) (neg2 b89)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b78 : ¬ v 78 := u8x0 (d9527 v h) b6 (neg2 b21) b10 b60 b444 b18 (neg2 b19)
  have b92 : ¬ v 92 := u3x0 (d21545 v h) b6 (neg2 b137)
  have b26 : ¬ v 26 := u4x0 h.g5.c458 (neg2 b29) (neg2 b42) (neg2 b45)
  have b153 : v 153 := u8x4 (d19130 v h) (neg2 b21) b78 b148 b26 b99 (neg2 b29) b18
  exact u2x2 h.g9.c816 (neg2 b153) b92

theorem d22004 (v : Nat → Prop) (h : Inputs v) : v 279 ∨ ¬ v 29 ∨ ¬ v 101 ∨ v 243 ∨ ¬ v 137 ∨ ¬ v 347 ∨ v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b279 : ¬ v 279 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b3 : v 3 := u6x4 (d18788 v h) (neg2 b275) b277 b280 b279 (neg2 b85)
  have b89 : v 89 := u5x0 (d18882 v h) (neg2 b275) b277 b279 b280
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b42 : v 42 := u3x2 h.g8.c765 (neg2 b137) (neg2 b89)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b2 : v 2 := u5x3 (d21127 v h) b10 b508 (neg2 b58) b60
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b26 : ¬ v 26 := u4x0 h.g5.c458 (neg2 b29) (neg2 b42) (neg2 b45)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b544 : ¬ v 544 := u6x1 (d19389 v h) (neg2 b21) b148 (neg2 b29) b149 b18
  have b4 : v 4 := u6x2 (d18804 v h) (neg2 b281) b283 (neg2 b85) b286 b285
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  exact u5x5 (d15476 v h) (neg2 b305) (neg2 b374) (neg2 b413) (neg2 b2) (neg2 b4)

theorem d22005 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 93 ∨ v 444 ∨ ¬ v 347 ∨ v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b3 : v 3 := u6x0 (d17363 v h) (neg2 b275) b138 b546 b414 b411
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b576 : v 576 := u6x2 (d10200 v h) (neg2 b281) b18 b578 b575 (neg2 b93)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d22006 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 444 ∨ ¬ v 347 ∨ v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b19 : ¬ v 19 := u10x0 (d22003 v h) (neg2 b137) b444 b277 (neg2 b45) b18 (neg2 b275) b60 (neg2 b17) (neg2 b21)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b279 : v 279 := u11x0 (d22004 v h) (neg2 b29) (neg2 b101) b243 (neg2 b137) (neg2 b347) b18 (neg2 b275) b60 (neg2 b17) b63
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b27 : ¬ v 27 := u4x0 h.g5.c463 (neg2 b29) (neg2 b43) (neg2 b45)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b10 : v 10 := u9x0 (d22005 v h) (neg2 b93) b444 (neg2 b347) b18 (neg2 b275) b60 (neg2 b17) b63
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b6 : ¬ v 6 := u4x0 h.g3.c267 (neg2 b10) (neg2 b43) (neg2 b45)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b287 : ¬ v 287 := u6x0 (d18912 v h) b291 b6 b292 b289 (neg2 b85)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u5x5 (d10344 v h) (neg2 b329) b18 b445 b443 b444

theorem d22007 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 347 ∨ v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b137 : ¬ v 137 := u8x0 (d22006 v h) b444 (neg2 b347) b18 (neg2 b275) b60 (neg2 b17) b63
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u2x1 (d21823 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b20 : ¬ v 20 := u7x4 (d21981 v h) b10 b430 b426 b414 (neg2 b17) b63
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b19 : v 19 := u8x3 (d20805 v h) (neg2 b281) b548 b576 b18 (neg2 b68) b444 b443
  have b6 : v 6 := u8x1 (d9527 v h) (neg2 b78) (neg2 b21) b10 b60 b444 b18 (neg2 b19)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d22008 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 39 ∨ v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b444 : v 444 := u7x0 (d22007 v h) (neg2 b347) b18 (neg2 b275) b60 (neg2 b17) b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b323 : ¬ v 323 := u4x2 (d16199 v h) b33 (neg2 b275) b508
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b7 : v 7 := u4x3 (d18801 v h) b394 b393 (neg2 b378)
  have b13 : ¬ v 13 := u3x1 (d18679 v h) (neg2 b7) (neg2 b39)
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b389 : v 389 := u5x4 (d9717 v h) (neg2 b61) (neg2 b377) b390 b5
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g6.c521 (neg2 b35) (neg2 b39) (neg2 b43) (neg2 b47)

theorem d22009 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b347 : ¬ v 347 := u7x0 (d22008 v h) (neg2 b39) b18 (neg2 b275) b60 (neg2 b17) b63
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b93 : ¬ v 93 := u9x0 (d20429 v h) b578 b23 b60 b411 b575 b576 b444 b18
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b329 : ¬ v 329 := u10x0 (d17403 v h) b18 (neg2 b509) (neg2 b86) b547 b575 b443 b548 b576 b444
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d22010 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b39 : ¬ v 39 := u6x0 (d22009 v h) b18 (neg2 b275) b60 (neg2 b17) b63
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b93 : ¬ v 93 := u5x4 (d10199 v h) b311 b576 b578 b575
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : ¬ v 329 := u10x0 (d17403 v h) b18 (neg2 b509) (neg2 b86) b547 b575 b443 b548 b576 b444
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d22011 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b347 : v 347 := u6x0 (d22010 v h) b18 (neg2 b275) b60 (neg2 b17) b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b444 : v 444 := u7x0 (d22007 v h) (neg2 b347) b18 (neg2 b275) b60 (neg2 b17) b63
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b52 : ¬ v 52 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  exact u6x6 (d15407 v h) b3 b508 (neg2 b58) b60 b10 b33

theorem d22012 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 410 ∨ ¬ v 45 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g4.c389 (neg2 b21) (neg2 b24) (neg2 b45)
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  exact u2x2 h.g24.c2144 (neg2 b409) b48

theorem d22013 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 347 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 275 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b529 : ¬ v 529 := u2x0 h.g30.c2624 b299
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b20 : ¬ v 20 := u4x1 (d21979 v h) (neg2 b18) (neg2 b17) b63
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b323 : ¬ v 323 := u4x2 (d16199 v h) b33 (neg2 b275) b508
  have b34 : v 34 := u7x2 (d13734 v h) b299 b33 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b23 : ¬ v 23 := u8x0 (d16653 v h) (neg2 b49) (neg2 b34) b533 (neg2 b17) b63 (neg2 b381) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b24 : ¬ v 24 := u7x0 (d22012 v h) b410 (neg2 b45) (neg2 b2) (neg2 b18) (neg2 b68) (neg2 b21)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b54 : ¬ v 54 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b49)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b530 : ¬ v 530 := u2x0 h.g30.c2629 b54
  exact u5x5 (d9988 v h) b63 (neg2 b380) b38 b529 b530

theorem d22014 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 402 ∨ ¬ v 45 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b45)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  exact u2x2 h.g24.c2122 (neg2 b401) b46

theorem d22016 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 44 ∨ ¬ v 3 ∨ v 422 ∨ ¬ v 33 ∨ v 60 ∨ ¬ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b43 : ¬ v 43 := u3x0 (d18669 v h) (neg2 b44) (neg2 b35)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d22017 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b18 : v 18 := u5x0 (d22011 v h) (neg2 b275) b60 (neg2 b17) b63
  have b20 : ¬ v 20 := u4x1 (d21979 v h) (neg2 b18) (neg2 b17) b63
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b33 : v 33 := u7x0 (d22013 v h) (neg2 b347) (neg2 b2) (neg2 b18) (neg2 b275) (neg2 b17) b63
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b425 : v 425 := u4x0 (d18768 v h) b426 (neg2 b378) b8
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b35 : ¬ v 35 := u7x0 (d22016 v h) (neg2 b44) (neg2 b3) b422 (neg2 b33) b60 (neg2 b377)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b5 : ¬ v 5 := u9x1 (d16060 v h) b63 (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d22018 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b18 : v 18 := u5x0 (d22011 v h) (neg2 b275) b60 (neg2 b17) b63
  have b20 : ¬ v 20 := u4x1 (d21979 v h) (neg2 b18) (neg2 b17) b63
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b347 : ¬ v 347 := u5x0 (d22017 v h) (neg2 b275) b60 (neg2 b17) b63
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b8 : ¬ v 8 := u5x2 (d19910 v h) (neg2 b275) (neg2 b323) b508 b60
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b35 : ¬ v 35 := u8x4 (d19298 v h) b281 (neg2 b3) b60 (neg2 b378) (neg2 b33) b8 (neg2 b377)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b5 : ¬ v 5 := u8x6 (d13611 v h) b347 (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b376)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d22019 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 18 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b20 : ¬ v 20 := u4x1 (d21979 v h) (neg2 b18) (neg2 b17) b63
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b275 : ¬ v 275 := u4x0 (d22018 v h) b60 (neg2 b17) b63
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b35 : ¬ v 35 := u8x4 (d19298 v h) b281 (neg2 b3) b60 (neg2 b378) (neg2 b33) b8 (neg2 b377)
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b5 : ¬ v 5 := u8x6 (d13611 v h) b347 (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b376)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d22020 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 414 ∨ v 33 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 375 ∨ v 60 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b5 : v 5 := u7x2 (d15166 v h) (neg2 b375) b35 b443 b508 b444 b33
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b6 : ¬ v 6 := u5x1 (d21503 v h) (neg2 b5) b20 b60 (neg2 b18)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d22021 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 52 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 389 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b51 : ¬ v 51 := u3x0 (d18675 v h) (neg2 b52) (neg2 b35)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d22022 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b275 : ¬ v 275 := u4x0 (d22018 v h) b60 (neg2 b17) b63
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b20 : ¬ v 20 := u4x1 (d21979 v h) (neg2 b18) (neg2 b17) b63
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b33 : ¬ v 33 := u5x0 (d22019 v h) (neg2 b18) b60 (neg2 b17) b63
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b34 : v 34 := u7x3 (d13506 v h) b347 b33 b63 (neg2 b17) (neg2 b18) (neg2 b376)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b35 : ¬ v 35 := u6x0 (d22021 v h) (neg2 b52) (neg2 b34) (neg2 b2) b389 (neg2 b68)
  have b5 : v 5 := u7x2 (d15166 v h) (neg2 b375) b35 b443 b508 b444 b33
  have b287 : ¬ v 287 := u3x1 h.g29.c2563 (neg2 b509) b35
  have b61 : ¬ v 61 := u7x5 (d15372 v h) b35 b37 (neg2 b299) b614 b586 b583
  have b414 : ¬ v 414 := u8x1 (d22020 v h) b35 b33 b20 (neg2 b18) (neg2 b375) b60 b508
  have b6 : ¬ v 6 := u5x1 (d21503 v h) (neg2 b5) b20 b60 (neg2 b18)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b136 : ¬ v 136 := u5x3 (d10499 v h) b414 b411 (neg2 b68) (neg2 b375)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b38 : ¬ v 38 := u7x6 (d19958 v h) (neg2 b52) b465 (neg2 b18) (neg2 b34) b61 (neg2 b380)
  have b137 : v 137 := u4x0 (d18961 v h) b138 b136 b42
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b64 : ¬ v 64 := u7x5 (d19587 v h) (neg2 b299) b38 b37 b614 b586 b583
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d22023 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 19 ∨ v 445 ∨ v 18 ∨ v 60 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b281 : ¬ v 281 := u8x0 (d20805 v h) b548 b576 b19 b18 (neg2 b68) b444 b443
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d22024 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 33 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b275 : ¬ v 275 := u4x0 (d22018 v h) b60 (neg2 b17) b63
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  exact u6x6 (d15406 v h) (neg2 b323) b3 b508 b60 b10 b33

theorem d22025 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 33 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b20 : ¬ v 20 := u5x0 (d22024 v h) b33 b60 (neg2 b17) b63
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b275 : ¬ v 275 := u4x0 (d22018 v h) b60 (neg2 b17) b63
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b18 : ¬ v 18 := u4x0 (d22022 v h) b60 (neg2 b17) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b19 : v 19 := u6x1 (d22023 v h) b20 b445 b18 b60 (neg2 b68)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b43 : ¬ v 43 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b41)
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  exact u4x4 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19) (neg2 b21)

theorem d22026 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b18 : ¬ v 18 := u4x0 (d22022 v h) b60 (neg2 b17) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b275 : ¬ v 275 := u4x0 (d22018 v h) b60 (neg2 b17) b63
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b20 : ¬ v 20 := u5x0 (d22024 v h) b33 b60 (neg2 b17) b63
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b445 : v 445 := u5x0 (d22025 v h) b33 b60 (neg2 b17) b63
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b19 : v 19 := u8x2 (d18996 v h) b550 (neg2 b287) b548 b578 b576 b547 b575
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  exact u5x5 (d9904 v h) b60 (neg2 b377) b6 b422 b421

theorem d22027 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 33 ∨ v 18 ∨ ¬ v 509 ∨ ¬ v 323 ∨ v 60 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  exact u8x8 (d19298 v h) b281 (neg2 b3) b60 (neg2 b378) (neg2 b35) (neg2 b33) b8 (neg2 b377)

theorem d22028 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b275 : ¬ v 275 := u4x0 (d22018 v h) b60 (neg2 b17) b63
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b18 : ¬ v 18 := u4x0 (d22022 v h) b60 (neg2 b17) b63
  have b33 : v 33 := u4x0 (d22026 v h) b60 (neg2 b17) b63
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b445 : ¬ v 445 := u7x0 (d22027 v h) (neg2 b33) b18 (neg2 b509) (neg2 b323) b60 (neg2 b58)
  have b19 : v 19 := u6x1 (d22023 v h) b20 b445 b18 b60 (neg2 b68)
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b521 : v 521 := u5x4 (d9980 v h) b63 (neg2 b377) b35 b522
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b41 : ¬ v 41 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b43)
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  exact u2x2 h.g25.c2204 (neg2 b417) b41

theorem d22029 (v : Nat → Prop) (h : Inputs v) : v 546 ∨ v 3 ∨ v 414 ∨ v 18 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : ¬ v 546 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b60 : v 60 := u3x0 (d22028 v h) (neg2 b17) b63
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b544 : ¬ v 544 := u5x0 (d21987 v h) b414 (neg2 b60) b413 b411
  have b8 : v 8 := u4x3 (d18830 v h) b414 b413 b411
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b533 : ¬ v 533 := u2x0 h.g30.c2636 (neg2 b311)
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b275 : ¬ v 275 := u6x1 (d17363 v h) b3 b138 b546 b414 b411
  have b14 : v 14 := u6x0 (d10137 v h) (neg2 b311) b546 b544 b543 (neg2 b85)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b534 : v 534 := u5x3 (d9992 v h) b63 (neg2 b381) b39 b533
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  exact u2x2 h.g30.c2638 (neg2 b534) b347

theorem d22030 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 445 ∨ v 18 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b60 : v 60 := u3x0 (d22028 v h) (neg2 b17) b63
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b8 : v 8 := u4x3 (d18830 v h) b414 b413 b411
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b3 : ¬ v 3 := u3x2 (d18658 v h) (neg2 b8) (neg2 b33)
  have b546 : v 546 := u6x0 (d22029 v h) b3 b414 b18 (neg2 b17) b63
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b323 : ¬ v 323 := u3x1 h.g31.c2736 (neg2 b546) b3
  have b530 : ¬ v 530 := u2x0 h.g30.c2628 (neg2 b353)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b529 : v 529 := u5x3 (d9988 v h) b63 (neg2 b380) b38 b530
  exact u2x2 h.g30.c2624 (neg2 b529) b299

theorem d22031 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 445 ∨ v 18 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b33 : ¬ v 33 := u5x0 (d22030 v h) b445 b18 (neg2 b17) b63
  have b60 : v 60 := u3x0 (d22028 v h) (neg2 b17) b63
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b614 : ¬ v 614 := u8x0 (d17424 v h) b445 (neg2 b21) b509 b443 b507 b444 b508
  have b41 : ¬ v 41 := u4x2 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b316 : v 316 := u4x3 (d18871 v h) b89 (neg2 b311) b313
  have b39 : ¬ v 39 := u6x3 (d21995 v h) (neg2 b34) b394 (neg2 b2) b406 (neg2 b68)
  exact u3x3 h.g18.c1603 (neg2 b316) (neg2 b102) b39

theorem d22032 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 18 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b60 : v 60 := u3x0 (d22028 v h) (neg2 b17) b63
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b587 : ¬ v 587 := u2x0 (d21907 v h) b69
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b8 : v 8 := u4x3 (d18830 v h) b414 b413 b411
  have b544 : ¬ v 544 := u5x0 (d21987 v h) b414 (neg2 b60) b413 b411
  have b33 : ¬ v 33 := u5x0 (d22030 v h) b445 b18 (neg2 b17) b63
  have b323 : v 323 := u5x0 (d22031 v h) b445 b18 (neg2 b17) b63
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b14 : ¬ v 14 := u3x1 (d18678 v h) (neg2 b39) (neg2 b8)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b546 : v 546 := u6x2 (d10137 v h) b14 (neg2 b311) b544 b543 (neg2 b85)
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b359 : ¬ v 359 := u3x1 h.g31.c2741 (neg2 b546) b14
  have b103 : ¬ v 103 := u3x1 (d18845 v h) b45 b243
  have b3 : v 3 := u3x2 h.g31.c2736 (neg2 b546) (neg2 b323)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  exact u6x6 (d18789 v h) (neg2 b299) (neg2 b85) b10 b304 b303 b301

theorem d22033 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 287 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d22034 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 19 ∨ v 389 ∨ ¬ v 23 ∨ v 405 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b13 : v 13 := u5x4 (d9724 v h) b59 (neg2 b381) b406 b405
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d22035 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b60 : v 60 := u3x0 (d22028 v h) (neg2 b17) b63
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b578 : ¬ v 578 := u3x0 (d22002 v h) (neg2 b17) b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b445 : v 445 := u4x0 (d22032 v h) b18 (neg2 b17) b63
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b509 : ¬ v 509 := u5x0 (d22033 v h) (neg2 b19) (neg2 b23) (neg2 b287) (neg2 b311)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d22036 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b60 : v 60 := u3x0 (d22028 v h) (neg2 b17) b63
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b18 : v 18 := u3x0 (d22035 v h) (neg2 b17) b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b20 : ¬ v 20 := u4x1 (d21979 v h) (neg2 b18) (neg2 b17) b63
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b275 : ¬ v 275 := u8x3 (d21999 v h) (neg2 b18) (neg2 b26) b580 (neg2 b347) b207 (neg2 b17) (neg2 b21)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d22037 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b68 : v 68 := u3x0 (d21978 v h) (neg2 b17) b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b60 : v 60 := u3x0 (d22028 v h) (neg2 b17) b63
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b18 : v 18 := u3x0 (d22035 v h) (neg2 b17) b63
  have b20 : ¬ v 20 := u4x1 (d21979 v h) (neg2 b18) (neg2 b17) b63
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b207 : ¬ v 207 := u2x0 (d19197 v h) b20
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b347 : ¬ v 347 := u3x0 (d22036 v h) (neg2 b17) b63
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b582 : v 582 := u6x2 (d10214 v h) (neg2 b299) b29 b579 (neg2 b94) b580
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  exact u3x3 h.g35.c3115 (neg2 b582) (neg2 b323) b25

theorem d22038 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 576 ∨ ¬ v 23 ∨ ¬ v 359 ∨ ¬ v 18 ∨ ¬ v 299 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b275 : v 275 := u2x1 h.g23.c2076 (neg2 b385)
  have b548 : v 548 := u7x5 (d15522 v h) b17 b550 b578 (neg2 b275) b576 (neg2 b68)
  have b444 : v 444 := u4x3 (d15634 v h) b17 (neg2 b275) (neg2 b323)
  exact u2x2 (d17491 v h) (neg2 b548) (neg2 b444)

theorem d22039 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 359 ∨ ¬ v 26 ∨ v 347 ∨ ¬ v 18 ∨ ¬ v 299 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b60 : ¬ v 60 := u7x0 (d22038 v h) b576 (neg2 b23) (neg2 b359) (neg2 b18) (neg2 b299) b63
  have b20 : v 20 := u4x1 (d21437 v h) b17 b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b42 : ¬ v 42 := u7x0 (d19932 v h) (neg2 b23) b534 (neg2 b381) (neg2 b20) b63 (neg2 b18)
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  exact u2x2 h.g29.c2593 (neg2 b517) b42

theorem d22040 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 582 ∨ ¬ v 94 ∨ ¬ v 26 ∨ v 518 ∨ ¬ v 18 ∨ ¬ v 299 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b20 : v 20 := u4x1 (d21437 v h) b17 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b89 : v 89 := u5x1 (d18884 v h) (neg2 b299) b303 b301 b304
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b25 : v 25 := u3x2 h.g35.c3115 (neg2 b582) (neg2 b323)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b42)
  have b560 : ¬ v 560 := u2x0 (d18703 v h) b44
  exact u4x4 (d10464 v h) b41 (neg2 b323) (neg2 b89) b560

theorem d22041 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 578 ∨ v 450 ∨ ¬ v 60 ∨ v 550 ∨ v 347 ∨ ¬ v 18 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b275 : v 275 := u8x0 (d16438 v h) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  have b19 : v 19 := u7x0 (d16279 v h) b578 b550 b17 (neg2 b275) (neg2 b61) (neg2 b68)
  exact u7x7 (d19921 v h) (neg2 b60) (neg2 b61) (neg2 b58) (neg2 b19) (neg2 b20) b347 (neg2 b18)

theorem d22042 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 208 ∨ ¬ v 26 ∨ v 347 ∨ ¬ v 18 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b23 : ¬ v 23 := u7x0 (d22039 v h) (neg2 b359) (neg2 b26) b347 (neg2 b18) (neg2 b299) b63
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b60 : v 60 := u8x0 (d22040 v h) (neg2 b582) (neg2 b94) (neg2 b26) b518 (neg2 b18) (neg2 b299) b63
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b20 : ¬ v 20 := u8x0 (d22041 v h) b578 b450 (neg2 b60) b550 b347 (neg2 b18) b63
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b86 : ¬ v 86 := u6x1 (d21058 v h) (neg2 b509) b17 b20 b444 (neg2 b58)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u2x2 (d18831 v h) b172 b173

theorem d22043 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 26 ∨ v 347 ∨ ¬ v 18 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b579 : ¬ v 579 := u2x1 (d21852 v h) b29
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b582 : ¬ v 582 := u7x0 (d22042 v h) (neg2 b208) (neg2 b26) b347 (neg2 b18) (neg2 b509) b63
  have b580 : v 580 := u6x5 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b28 : v 28 := u2x1 (d18662 v h) (neg2 b580)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b20 : ¬ v 20 := u4x1 h.g3.c317 (neg2 b18) (neg2 b26) (neg2 b28)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b444 : ¬ v 444 := u2x1 (d18691 v h) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : ¬ v 86 := u2x1 h.g12.c1090 (neg2 b222)
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d22044 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 347 ∨ ¬ v 18 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b208 : ¬ v 208 := u6x0 (d22043 v h) (neg2 b26) b347 (neg2 b18) (neg2 b509) b63
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  have b69 : ¬ v 69 := u3x2 (d14252 v h) b208 b29
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b27 : v 27 := u2x1 (d18939 v h) (neg2 b207)
  have b20 : v 20 := u2x1 (d19197 v h) (neg2 b207)
  have b444 : v 444 := u3x1 (d17691 v h) (neg2 b207) b443
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b275 : v 275 := u10x1 (d17551 v h) (neg2 b18) (neg2 b172) b138 (neg2 b68) b59 (neg2 b21) (neg2 b58) (neg2 b378) (neg2 b444)
  exact u5x5 (d9479 v h) (neg2 b275) b17 b19 (neg2 b86) (neg2 b323)

theorem d22045 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ ¬ v 18 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b26 : ¬ v 26 := u5x0 (d22044 v h) b347 (neg2 b18) (neg2 b509) b63
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b20 : v 20 := u4x1 (d21437 v h) b17 b60 (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b23 : ¬ v 23 := u7x1 (d19932 v h) (neg2 b42) b534 (neg2 b381) (neg2 b20) b63 (neg2 b18)
  have b44 : ¬ v 44 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b42)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b68 : ¬ v 68 := u7x5 (d16191 v h) (neg2 b21) (neg2 b2) b397 (neg2 b20) (neg2 b52) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : v 59 := u5x0 (d9720 v h) (neg2 b379) b9 b397 b398
  have b444 : ¬ v 444 := u6x4 (d21969 v h) b17 b578 b398 (neg2 b93) (neg2 b379)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  exact u7x7 (d20936 v h) b23 b17 (neg2 b93) b576 b444 (neg2 b58) b443

theorem d22046 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b347 : v 347 := u4x0 (d22045 v h) (neg2 b18) (neg2 b509) b63
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b59 : v 59 := u5x0 (d9720 v h) (neg2 b379) b9 b397 b398
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b60 : v 60 := u3x1 (d21272 v h) b58 (neg2 b18)
  exact u2x2 (d13455 v h) (neg2 b60) (neg2 b69)

theorem d22047 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b59 : v 59 := u5x0 (d9720 v h) (neg2 b379) b9 b397 b398
  have b373 : v 373 := u5x2 (d10590 v h) b9 b375 (neg2 b299) (neg2 b379)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b7 : v 7 := u2x1 (d18693 v h) (neg2 b373)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b1 : ¬ v 1 := u3x0 (d18715 v h) (neg2 b7) (neg2 b33)
  have b540 : v 540 := u6x3 (d11689 v h) b9 (neg2 b347) (neg2 b299) b539 (neg2 b84)
  exact u3x3 h.g31.c2679 (neg2 b540) (neg2 b59) b1

theorem d22048 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x2 (d21535 v h) (neg2 b59) b138
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b28 : ¬ v 28 := u3x0 (d18724 v h) (neg2 b25) (neg2 b33)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b4 : v 4 := u6x4 (d19207 v h) (neg2 b299) (neg2 b85) (neg2 b379) b10 b8
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d22049 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 69 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b59 : ¬ v 59 := u3x0 (d22048 v h) (neg2 b509) b63
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b411 : ¬ v 411 := u4x3 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b375)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u3x0 (d18710 v h) (neg2 b375) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b58 : ¬ v 58 := u7x6 (d22027 v h) (neg2 b445) (neg2 b33) b18 (neg2 b509) (neg2 b323) b60
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b540 : v 540 := u7x4 (d21268 v h) b1 (neg2 b379) (neg2 b84) b373 b507 b508
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  exact u2x2 h.g31.c2677 (neg2 b540) b64

theorem d22050 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b59 : ¬ v 59 := u3x0 (d22048 v h) (neg2 b509) b63
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b327 : ¬ v 327 := u2x1 (d21826 v h) (neg2 b69)
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g25.c2191 (neg2 b414) (neg2 b323)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b444 : v 444 := u4x0 (d22049 v h) (neg2 b69) (neg2 b509) b63
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b378 : ¬ v 378 := u4x2 (d18768 v h) b425 b426 b8
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b316 : v 316 := u5x0 (d18872 v h) (neg2 b311) b313 b14 (neg2 b85)
  have b328 : v 328 := u6x5 (d19117 v h) (neg2 b323) b325 (neg2 b69) b327 (neg2 b137)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b31 : v 31 := u3x2 h.g18.c1602 (neg2 b316) (neg2 b101)
  have b25 : v 25 := u3x2 h.g19.c1702 (neg2 b328) (neg2 b101)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d22051 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 33 ∨ ¬ v 378 ∨ ¬ v 68 ∨ v 550 ∨ v 578 ∨ ¬ v 53 ∨ ¬ v 323 ∨ v 18 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b281 : ¬ v 281 := u8x0 (d15771 v h) b576 b548 b578 b550 (neg2 b68) (neg2 b376) b18
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  exact u3x3 (d18658 v h) (neg2 b8) (neg2 b33) (neg2 b3)

theorem d22052 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b69 : ¬ v 69 := u3x0 (d22050 v h) (neg2 b509) b63
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b59 : ¬ v 59 := u3x0 (d22048 v h) (neg2 b509) b63
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b444 : ¬ v 444 := u10x0 (d22051 v h) (neg2 b33) (neg2 b378) (neg2 b68) b550 b578 (neg2 b53) (neg2 b323) b18 (neg2 b21)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b60 : v 60 := u7x5 (d22027 v h) (neg2 b445) (neg2 b33) b18 (neg2 b509) (neg2 b323) (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b19 : v 19 := u7x2 (d19897 v h) (neg2 b287) b576 (neg2 b323) b548 b17 (neg2 b58)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  exact u5x5 (d22033 v h) (neg2 b509) (neg2 b19) (neg2 b23) (neg2 b287) (neg2 b311)

theorem d22053 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 576 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 323 ∨ v 18 ∨ ¬ v 509 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b19 : v 19 := u7x2 (d19897 v h) (neg2 b287) b576 (neg2 b323) b548 b17 (neg2 b58)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  exact u5x5 (d22033 v h) (neg2 b509) (neg2 b19) (neg2 b23) (neg2 b287) (neg2 b311)

theorem d22054 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ v 576 ∨ v 444 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b59 : ¬ v 59 := u3x0 (d22048 v h) (neg2 b509) b63
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b69 : ¬ v 69 := u3x0 (d22050 v h) (neg2 b509) b63
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b60 : ¬ v 60 := u8x0 (d22053 v h) b576 b444 (neg2 b58) (neg2 b323) b18 (neg2 b509) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b79 : ¬ v 79 := u3x2 (d21527 v h) b69 b17
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b86 : ¬ v 86 := u9x3 (d17407 v h) b17 (neg2 b323) (neg2 b509) b547 b575 b548 b576 b444
  have b19 : v 19 := u7x2 (d19897 v h) (neg2 b287) b576 (neg2 b323) b548 b17 (neg2 b58)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b20 : ¬ v 20 := u3x1 (d18713 v h) (neg2 b35) (neg2 b19)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b8 : v 8 := u11x3 (d21075 v h) (neg2 b173) b79 (neg2 b6) b20 b17 (neg2 b29) (neg2 b21) b444 (neg2 b58) b443
  exact u3x3 (d18657 v h) (neg2 b35) (neg2 b8) (neg2 b6)

theorem d22055 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 444 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b59 : ¬ v 59 := u3x0 (d22048 v h) (neg2 b509) b63
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b347 : ¬ v 347 := u3x0 (d22047 v h) (neg2 b509) b63
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b33 : ¬ v 33 := u3x0 (d22052 v h) (neg2 b509) b63
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b69 : ¬ v 69 := u3x0 (d22050 v h) (neg2 b509) b63
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b79 : ¬ v 79 := u3x2 (d21527 v h) b69 b17
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b60 : ¬ v 60 := u8x0 (d22053 v h) b576 b444 (neg2 b58) (neg2 b323) b18 (neg2 b509) b17
  have b3 : v 3 := u6x3 (d15831 v h) b17 (neg2 b58) b18 b444 b60
  have b548 : v 548 := u5x0 (d22054 v h) b576 b444 (neg2 b509) b63
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b20 : v 20 := u2x1 (d18704 v h) (neg2 b548)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b6 : ¬ v 6 := u3x2 (d18657 v h) (neg2 b35) (neg2 b8)
  exact u12x12 (d19666 v h) (neg2 b41) (neg2 b8) b79 (neg2 b3) b538 b530 (neg2 b380) (neg2 b382) b6 b183 (neg2 b64) b63

theorem d22056 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b603 : ¬ v 603 := u1x0 (d21663 v h) 
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b59 : ¬ v 59 := u3x0 (d22048 v h) (neg2 b509) b63
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : ¬ v 33 := u3x0 (d22052 v h) (neg2 b509) b63
  have b275 : ¬ v 275 := u4x1 (d16199 v h) b33 (neg2 b323) b508
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b69 : ¬ v 69 := u3x0 (d22050 v h) (neg2 b509) b63
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b79 : ¬ v 79 := u3x2 (d21527 v h) b69 b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b576 : v 576 := u4x0 (d22055 v h) b444 (neg2 b509) b63
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b6 : ¬ v 6 := u3x2 (d18657 v h) (neg2 b35) (neg2 b8)
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b53) (neg2 b55)
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b604 : ¬ v 604 := u3x0 h.g38.c3361 (neg2 b65) b23
  have b86 : ¬ v 86 := u6x3 (d17441 v h) b550 (neg2 b445) (neg2 b509) b547 b548
  have b100 : ¬ v 100 := u6x2 (d10261 v h) b19 (neg2 b287) b604 b603 b606
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  exact u8x8 (d19523 v h) (neg2 b7) (neg2 b8) b182 b177 b5 b79 b100 b6

theorem d22057 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b603 : ¬ v 603 := u1x0 (d21663 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b18 : ¬ v 18 := u3x0 (d22046 v h) (neg2 b509) b63
  have b347 : ¬ v 347 := u3x0 (d22047 v h) (neg2 b509) b63
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b59 : ¬ v 59 := u3x0 (d22048 v h) (neg2 b509) b63
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b69 : ¬ v 69 := u3x0 (d22050 v h) (neg2 b509) b63
  have b587 : ¬ v 587 := u2x0 (d21907 v h) b69
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b349 : ¬ v 349 := u3x0 h.g21.c1858 (neg2 b58) b9
  have b301 : ¬ v 301 := u3x0 h.g17.c1486 (neg2 b58) b9
  have b33 : ¬ v 33 := u3x0 (d22052 v h) (neg2 b509) b63
  have b275 : ¬ v 275 := u4x1 (d16199 v h) b33 (neg2 b323) b508
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b444 : v 444 := u3x0 (d22056 v h) (neg2 b509) b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b281 : ¬ v 281 := u8x0 (d15771 v h) b576 b548 b578 b550 (neg2 b68) (neg2 b376) b18
  have b35 : v 35 := u7x0 (d15372 v h) b37 (neg2 b299) b614 b586 (neg2 b61) b583
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b592 : ¬ v 592 := u2x0 (d18707 v h) b52
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b55 : v 55 := u8x0 (d15250 v h) b405 (neg2 b8) (neg2 b7) b437 b60 (neg2 b381) b59
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b10 : ¬ v 10 := u18x16 (d15567 v h) (neg2 b3) (neg2 b41) b63 (neg2 b20) (neg2 b8) (neg2 b299) b614 b586 (neg2 b7) (neg2 b323) (neg2 b61) b526 (neg2 b58) b603 b547 b575 b583
  have b359 : ¬ v 359 := u5x0 (d15254 v h) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)
  have b6 : ¬ v 6 := u3x2 (d18657 v h) (neg2 b35) (neg2 b8)
  have b44 : ¬ v 44 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b41)
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b53) (neg2 b55)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b29 : ¬ v 29 := u7x4 (d14989 v h) b281 (neg2 b58) (neg2 b27) b6 b10 b60
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b588 : ¬ v 588 := u2x0 (d18701 v h) b44
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b94 : ¬ v 94 := u6x4 (d10214 v h) (neg2 b299) b29 b582 b579 b580
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b39 : ¬ v 39 := u4x1 h.g6.c549 (neg2 b35) (neg2 b51) (neg2 b55)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b95 : ¬ v 95 := u6x3 (d10219 v h) b37 (neg2 b299) b586 b584 b583
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  exact u10x10 (d20696 v h) (neg2 b102) (neg2 b87) b303 b351 b301 b349 b29 b507 b37 b508

theorem d22058 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 444 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b68 : ¬ v 68 := u6x5 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b323)
  have b93 : ¬ v 93 := u6x3 (d21969 v h) b17 b578 b398 (neg2 b444) (neg2 b379)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  exact u2x2 h.g10.c905 (neg2 b173) b93

theorem d22059 (v : Nat → Prop) (h : Inputs v) : v 578 ∨ ¬ v 444 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : ¬ v 578 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b323 : ¬ v 323 := u3x0 (d22058 v h) (neg2 b444) b63
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b93 : ¬ v 93 := u6x3 (d21969 v h) b17 b578 b398 (neg2 b444) (neg2 b379)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b18 : ¬ v 18 := u10x1 (d17598 v h) (neg2 b379) b394 b386 b398 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b550 : v 550 := u7x1 (d15522 v h) b17 b578 (neg2 b275) b576 b548 (neg2 b68)
  have b136 : v 136 := u3x0 (d21534 v h) b18 (neg2 b86)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b329 : ¬ v 329 := u3x1 h.g32.c2778 (neg2 b550) b18
  have b2 : v 2 := u2x1 (d21825 v h) (neg2 b136)
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b11 : ¬ v 11 := u3x1 (d18717 v h) (neg2 b7) (neg2 b38)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b606 : ¬ v 606 := u3x0 h.g38.c3376 (neg2 b353) b22
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b19 : ¬ v 19 := u8x0 (d15893 v h) (neg2 b45) (neg2 b21) b422 (neg2 b20) (neg2 b377) (neg2 b8) b60
  have b12 : ¬ v 12 := u3x0 (d18668 v h) (neg2 b8) (neg2 b38)
  have b35 : v 35 := u7x3 (d19710 v h) (neg2 b281) (neg2 b61) b586 b34 b583 b614
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b6 : ¬ v 6 := u3x2 (d18657 v h) (neg2 b35) (neg2 b8)
  have b100 : ¬ v 100 := u5x2 (d10487 v h) (neg2 b275) b17 b604 b606
  exact u8x8 (d19523 v h) (neg2 b7) (neg2 b8) b182 b177 b5 b79 b100 b6

theorem d22060 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 444 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b578 : v 578 := u3x0 (d22059 v h) (neg2 b444) b63
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b606 : ¬ v 606 := u3x0 h.g38.c3377 (neg2 b359) b23
  have b323 : ¬ v 323 := u3x0 (d22058 v h) (neg2 b444) b63
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b18 : ¬ v 18 := u6x5 (d16256 v h) b323 (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b19 : ¬ v 19 := u8x0 (d15893 v h) (neg2 b45) (neg2 b21) b422 (neg2 b20) (neg2 b377) (neg2 b8) b60
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b35 : v 35 := u6x0 (d15554 v h) b586 b614 (neg2 b275) (neg2 b61) b33
  have b100 : ¬ v 100 := u5x2 (d10487 v h) (neg2 b275) b17 b604 b606
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b6 : ¬ v 6 := u3x2 (d18657 v h) (neg2 b35) (neg2 b8)
  exact u8x8 (d19523 v h) (neg2 b7) (neg2 b8) b182 b177 b5 b79 b100 b6

theorem d22061 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 444 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b68 : ¬ v 68 := u3x0 (d22060 v h) (neg2 b444) b63
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b323 : ¬ v 323 := u3x0 (d22058 v h) (neg2 b444) b63
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b378 : ¬ v 378 := u10x8 (d17598 v h) (neg2 b379) (neg2 b18) b394 b386 b398 (neg2 b21) b59 (neg2 b376) (neg2 b20)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  exact u2x2 h.g27.c2402 b378 (neg2 b58)

theorem d22062 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b578 : v 578 := u3x0 (d22059 v h) (neg2 b444) b63
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b68 : ¬ v 68 := u3x0 (d22060 v h) (neg2 b444) b63
  have b136 : ¬ v 136 := u2x0 (d21824 v h) b68
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b3 : v 3 := u4x1 (d20066 v h) b68 (neg2 b444) b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b18 : ¬ v 18 := u3x0 (d22061 v h) (neg2 b444) b63
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b411 : ¬ v 411 := u4x3 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b374)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b543 : ¬ v 543 := u3x0 h.g31.c2716 (neg2 b381) b14
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b4 : v 4 := u6x1 (d10140 v h) (neg2 b281) b546 b544 b543 (neg2 b85)
  exact u5x5 (d15476 v h) (neg2 b305) (neg2 b374) (neg2 b413) (neg2 b2) (neg2 b4)

theorem d22063 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 44 ∨ ¬ v 275 ∨ v 138 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b444 : ¬ v 444 := u2x0 (d22062 v h) b63
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b279 : ¬ v 279 := u2x1 (d21827 v h) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b280 : v 280 := u7x5 (d19115 v h) (neg2 b275) b277 (neg2 b2) (neg2 b69) b279 (neg2 b137)
  have b103 : ¬ v 103 := u4x1 (d18963 v h) b44 b207 b208
  exact u2x2 h.g15.c1326 (neg2 b280) b103

theorem d22064 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 18 ∨ ¬ v 20 ∨ v 60 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b444 : ¬ v 444 := u2x0 (d22062 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b378 : v 378 := u5x0 (d22063 v h) b44 (neg2 b275) b138 b63
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b5 : ¬ v 5 := u3x1 (d18652 v h) (neg2 b35) (neg2 b7)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b69 : ¬ v 69 := u4x3 (d19714 v h) b33 b18 (neg2 b20)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b619 : ¬ v 619 := u2x0 (d21898 v h) b69
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b317 : ¬ v 317 := u12x0 (d17493 v h) (neg2 b413) b426 b60 b394 (neg2 b374) b59 (neg2 b379) (neg2 b347) (neg2 b21) (neg2 b378) (neg2 b20)
  have b311 : ¬ v 311 := u5x0 (d15257 v h) (neg2 b7) (neg2 b8) (neg2 b413) (neg2 b374)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b52 : ¬ v 52 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b49)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b564 : ¬ v 564 := u2x0 (d18696 v h) b52
  have b620 : ¬ v 620 := u2x0 (d18700 v h) b52
  have b592 : ¬ v 592 := u2x0 (d18707 v h) b52
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b90 : v 90 := u5x1 (d18818 v h) (neg2 b335) b339 b340 b337
  have b305 : v 305 := u4x0 (d10175 v h) (neg2 b90) b564 b563
  have b11 : v 11 := u3x2 h.g23.c2061 (neg2 b374) (neg2 b305)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d22065 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 20 ∨ v 60 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b444 : ¬ v 444 := u2x0 (d22062 v h) b63
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b59 : v 59 := u5x0 (d22064 v h) b18 (neg2 b20) b60 b63
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b3 : v 3 := u3x2 (d21535 v h) (neg2 b59) b138
  have b86 : ¬ v 86 := u3x2 (d21531 v h) b68 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b378 : ¬ v 378 := u9x5 (d20414 v h) b8 (neg2 b21) b60 (neg2 b20) (neg2 b379) b444 b18 b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b19 : v 19 := u9x0 (d19224 v h) b411 b8 b444 b576 (neg2 b93) b18 b443 b575
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  exact u8x8 (d19103 v h) (neg2 b25) b35 b189 (neg2 b33) b194 b27 b86 b79

theorem d22066 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 60 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b444 : ¬ v 444 := u2x0 (d22062 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u4x0 (d22065 v h) (neg2 b20) b60 b63
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b68 : ¬ v 68 := u6x3 (d16256 v h) b323 (neg2 b20) (neg2 b21) (neg2 b376) (neg2 b18)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b59 : v 59 := u10x6 (d17598 v h) (neg2 b379) (neg2 b18) b394 b386 b398 (neg2 b21) (neg2 b376) (neg2 b378) (neg2 b20)
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b23 : ¬ v 23 := u7x3 (d19934 v h) (neg2 b50) b533 (neg2 b18) (neg2 b20) (neg2 b381) b63
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u7x7 (d20936 v h) b23 b17 (neg2 b93) b576 b444 (neg2 b58) b443

theorem d22067 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 378 ∨ v 60 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b20 : ¬ v 20 := u3x0 (d22066 v h) b60 b63
  have b18 : ¬ v 18 := u4x3 (d21437 v h) b17 b20 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b444 : ¬ v 444 := u2x0 (d22062 v h) b63
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b3 : v 3 := u3x2 (d21535 v h) (neg2 b59) b138
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b28 : ¬ v 28 := u3x0 (d18724 v h) (neg2 b25) (neg2 b33)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b4 : v 4 := u8x0 (d19760 v h) (neg2 b85) b508 b507 b60 (neg2 b379) b8 b10
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g38.c3414 (neg2 b610) (neg2 b335) b27

theorem d22068 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 20 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b444 : ¬ v 444 := u2x0 (d22062 v h) b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b86 : ¬ v 86 := u9x3 (d17389 v h) b17 (neg2 b275) b509 b443 b548 b507 b444 b508
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b19 : v 19 := u6x4 (d12004 v h) (neg2 b275) b576 b444 b17 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d22069 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b444 : ¬ v 444 := u2x0 (d22062 v h) b63
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b20 : ¬ v 20 := u3x0 (d22066 v h) b60 b63
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b18 : ¬ v 18 := u4x3 (d21437 v h) b17 b20 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b275 : ¬ v 275 := u3x0 (d22068 v h) b20 b63
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b373 : v 373 := u5x4 (d10306 v h) b9 (neg2 b379) b374 b375
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b59 : v 59 := u5x0 (d9720 v h) (neg2 b379) b9 b397 b398
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b25 : v 25 := u2x1 (d18659 v h) (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b3 : v 3 := u3x2 (d21535 v h) (neg2 b59) b138
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b378 : ¬ v 378 := u4x1 (d22067 v h) (neg2 b59) b60 b63
  have b86 : ¬ v 86 := u3x2 (d21531 v h) b68 b17
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b28 : ¬ v 28 := u3x0 (d18724 v h) (neg2 b25) (neg2 b33)
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b4 : v 4 := u8x0 (d19760 v h) (neg2 b85) b508 b507 b60 (neg2 b379) b8 b10
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b6 : v 6 := u13x7 (d21162 v h) b27 b544 b79 (neg2 b85) b187 b182 b136 b189 b184 b444 b608 b60
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  exact u6x6 (d20394 v h) b87 b8 b94 (neg2 b19) b20 (neg2 b6)

theorem d22070 (v : Nat → Prop) (h : Inputs v) : v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected z
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b21 : v 21 := u2x0 (d21973 v h) b63
  have b17 : ¬ v 17 := u2x0 (d22037 v h) b63
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b509 : ¬ v 509 := u2x0 (d22057 v h) b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b444 : ¬ v 444 := u2x0 (d22062 v h) b63
  have b60 : v 60 := u2x0 (d22069 v h) b63
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b20 : v 20 := u3x1 (d22068 v h) (neg2 b275) b63
  have b18 : ¬ v 18 := u6x5 (d16256 v h) b323 (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b35 : v 35 := u5x0 (d10121 v h) (neg2 b335) b509 b508 b507
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : ¬ v 93 := u6x5 (d12004 v h) (neg2 b275) b576 b444 b17 b19
  exact u2x2 h.g10.c905 (neg2 b173) b93

theorem d22071 (v : Nat → Prop) (h : Inputs v) : v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected z
  have b63 : v 63 := u1x0 (d22070 v h) 
  exact u2x2 (d18726 v h) (neg2 b63) b29

theorem d22072 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b349 : v 349 := Classical.byContradiction (fun z => rejected z)
  have b63 : v 63 := u1x0 (d22070 v h) 
  exact u2x2 h.g21.c1857 (neg2 b349) (neg2 b63)

theorem d22073 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 := by
  apply Classical.byContradiction
  intro rejected
  have b301 : v 301 := Classical.byContradiction (fun z => rejected z)
  have b63 : v 63 := u1x0 (d22070 v h) 
  exact u2x2 h.g17.c1485 (neg2 b301) (neg2 b63)

theorem d22074 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected z)
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  exact u3x3 h.g31.c2683 (neg2 b540) (neg2 b63) b9

theorem d22075 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected z)
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  exact u3x3 h.g23.c2052 (neg2 b373) (neg2 b63) b9

theorem d22078 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 608 ∨ v 3 ∨ v 25 ∨ v 544 ∨ ¬ v 379 ∨ ¬ v 8 ∨ ¬ v 85 ∨ v 508 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b40 : ¬ v 40 := u3x2 (d18728 v h) (neg2 b16) (neg2 b8)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : v 509 := u5x2 (d10123 v h) b40 (neg2 b365) b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d22079 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b137 : v 137 := u4x0 (d21988 v h) (neg2 b60) b444 (neg2 b21)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b544 : ¬ v 544 := u5x0 (d21987 v h) b414 (neg2 b60) b413 b411
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g2.c172 (neg2 b10) (neg2 b17) (neg2 b21)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b275 : ¬ v 275 := u10x0 (d22078 v h) b608 b3 b25 b544 (neg2 b379) (neg2 b8) (neg2 b85) b508 (neg2 b101)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u3x3 (d18728 v h) (neg2 b16) (neg2 b8) (neg2 b40)

theorem d22080 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 275 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 19 ∨ v 576 ∨ ¬ v 93 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b137 : v 137 := u4x0 (d21988 v h) (neg2 b60) b444 (neg2 b21)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b68 : v 68 := u4x1 (d18807 v h) b25 b70 b69
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b7 : ¬ v 7 := u11x6 (d19869 v h) b397 (neg2 b8) (neg2 b10) (neg2 b26) (neg2 b29) b385 b59 (neg2 b376) (neg2 b379) (neg2 b34)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b52 : ¬ v 52 := u4x2 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b53)
  exact u2x2 h.g23.c2103 (neg2 b394) b52

theorem d22081 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 317 ∨ v 328 ∨ v 59 ∨ v 411 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 52 ∨ ¬ v 2 ∨ v 50 ∨ ¬ v 323 ∨ v 522 ∨ v 409 ∨ v 389 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 173 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b473 : ¬ v 473 := u2x0 h.g27.c2395 (neg2 b317)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b4 : ¬ v 4 := u3x0 (d18685 v h) (neg2 b34) (neg2 b8)
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b591 : ¬ v 591 := u3x0 h.g36.c3215 (neg2 b376) b50
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b299 : ¬ v 299 := u7x4 (d11698 v h) (neg2 b63) b543 b411 b10 b4 (neg2 b85)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b35 : ¬ v 35 := u6x0 (d22021 v h) (neg2 b52) (neg2 b34) (neg2 b2) b389 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b61 : ¬ v 61 := u5x0 (d9981 v h) (neg2 b377) b35 b522 b521
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b56 : ¬ v 56 := u4x3 h.g3.c302 (neg2 b8) (neg2 b16) (neg2 b52)
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  have b97 : ¬ v 97 := u5x2 (d10238 v h) b56 (neg2 b317) b592 b591
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b24 : v 24 := u5x2 (d9948 v h) b61 (neg2 b382) b473 b474
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b1 : ¬ v 1 := u4x0 h.g0.c35 (neg2 b15) (neg2 b17) (neg2 b24)
  have b325 : v 325 := u5x2 (d18816 v h) b90 (neg2 b323) b328 b327
  exact u3x3 h.g19.c1678 (neg2 b325) (neg2 b58) b1

theorem d22082 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 8 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 275 ∨ ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b508 : v 508 := u6x0 (d22079 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b52) (neg2 b53)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u9x0 (d22080 v h) b275 (neg2 b17) (neg2 b34) b19 b576 (neg2 b93) (neg2 b60) b444
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b347 : ¬ v 347 := u9x0 (d19019 v h) b548 b21 b443 b547 b444 b575 b576 b19
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b552 : ¬ v 552 := u2x0 (d21844 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b137 : ¬ v 137 := u18x0 (d22081 v h) (neg2 b317) b328 b59 b411 b10 (neg2 b8) (neg2 b52) (neg2 b2) b50 (neg2 b323) b522 b409 b389 (neg2 b17) (neg2 b508) (neg2 b173) (neg2 b60)
  have b18 : v 18 := u3x1 (d18909 v h) b137 b136
  have b138 : v 138 := u3x1 (d18962 v h) b137 b136
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b51 : ¬ v 51 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b52)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b94 : ¬ v 94 := u5x0 (d13751 v h) (neg2 b2) (neg2 b138) (neg2 b5) (neg2 b173)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  exact u6x6 (d10154 v h) b32 (neg2 b317) b554 b552 b551 (neg2 b87)

theorem d22083 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 275 ∨ ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b508 : v 508 := u6x0 (d22079 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u9x0 (d22080 v h) b275 (neg2 b17) (neg2 b34) b19 b576 (neg2 b93) (neg2 b60) b444
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b347 : ¬ v 347 := u9x0 (d19019 v h) b548 b21 b443 b547 b444 b575 b576 b19
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b52) (neg2 b53)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b25 : v 25 := u11x0 (d22082 v h) (neg2 b8) (neg2 b379) (neg2 b378) b275 (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b18 : ¬ v 18 := u4x1 h.g3.c309 (neg2 b17) (neg2 b25) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b317 : ¬ v 317 := u18x1 (d22081 v h) (neg2 b137) b328 b59 b411 b10 (neg2 b8) (neg2 b52) (neg2 b2) b50 (neg2 b323) b522 b409 b389 (neg2 b17) (neg2 b508) (neg2 b173) (neg2 b60)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d22084 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 317 ∨ v 554 ∨ v 25 ∨ v 20 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 2 ∨ v 592 ∨ v 591 ∨ ¬ v 53 ∨ v 551 ∨ v 552 := by
  apply Classical.byContradiction
  intro rejected
  have b327 : v 327 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b94 : ¬ v 94 := u3x1 h.g19.c1695 (neg2 b327) b25
  have b56 : v 56 := u5x0 (d10238 v h) (neg2 b317) (neg2 b97) b592 b591
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  have b32 : ¬ v 32 := u4x1 h.g6.c501 (neg2 b29) (neg2 b53) (neg2 b56)
  exact u6x6 (d10154 v h) b32 (neg2 b317) b554 b552 b551 (neg2 b87)

theorem d22085 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 610 ∨ v 614 ∨ v 607 ∨ ¬ v 34 ∨ v 608 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  have b30 : v 30 := u6x0 (d10267 v h) (neg2 b305) b610 b608 (neg2 b101) b607
  exact u4x4 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34) (neg2 b38)

theorem d22086 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 378 ∨ v 275 ∨ ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b540 : ¬ v 540 := u1x0 (d22074 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b508 : v 508 := u6x0 (d22079 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b552 : ¬ v 552 := u2x0 (d21844 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b539 : ¬ v 539 := u2x0 (d21890 v h) b69
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b563 : ¬ v 563 := u3x0 h.g33.c2918 (neg2 b376) b50
  have b591 : ¬ v 591 := u3x0 h.g36.c3215 (neg2 b376) b50
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b564 : ¬ v 564 := u3x0 h.g33.c2927 (neg2 b60) b50
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b8 : ¬ v 8 := u10x0 (d22083 v h) (neg2 b379) (neg2 b378) b275 (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b18 : v 18 := u9x6 (d19224 v h) b19 b411 b8 b444 b576 (neg2 b93) b443 b575
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b327 : ¬ v 327 := u13x0 (d22084 v h) (neg2 b317) b554 b25 b20 (neg2 b18) b7 (neg2 b2) b592 b591 (neg2 b53) b551 b552
  have b305 : ¬ v 305 := u10x0 (d22085 v h) b610 b614 b607 (neg2 b34) b608 b612 (neg2 b102) (neg2 b101) (neg2 b26)
  have b90 : ¬ v 90 := u4x1 (d10175 v h) b305 b564 b563
  have b84 : ¬ v 84 := u5x4 (d10127 v h) b305 b542 b540 b539
  have b87 : ¬ v 87 := u5x4 (d10151 v h) b305 b554 b552 b551
  have b325 : v 325 := u5x2 (d18816 v h) b90 (neg2 b323) b328 b327
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  have b58 : ¬ v 58 := u3x1 h.g19.c1678 (neg2 b325) b1
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  exact u5x5 (d18940 v h) b117 b25 b118 b119 b58

theorem d22087 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 21 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 81 ∨ v 291 ∨ v 339 ∨ ¬ v 173 ∨ v 69 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b70 : v 70 := u4x3 (d10549 v h) (neg2 b63) b68 b69
  have b3 : v 3 := u3x2 (d18770 v h) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b94 : ¬ v 94 := u2x1 (d21857 v h) (neg2 b70)
  have b35 : ¬ v 35 := u4x3 (d10460 v h) (neg2 b34) (neg2 b138) (neg2 b91)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  exact u16x16 (d21233 v h) b443 (neg2 b101) (neg2 b87) b291 b339 (neg2 b17) (neg2 b3) b337 b289 (neg2 b29) b81 b35 b21 (neg2 b6) b444 (neg2 b173)

theorem d22088 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b508 : v 508 := u6x0 (d22079 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b21 : ¬ v 21 := u9x0 (d22080 v h) b275 (neg2 b17) (neg2 b34) b19 b576 (neg2 b93) (neg2 b60) b444
  have b379 : v 379 := u10x0 (d22087 v h) b21 (neg2 b17) (neg2 b34) b81 b291 b339 (neg2 b173) b69 b444
  have b378 : ¬ v 378 := u9x1 (d22086 v h) (neg2 b379) b275 (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b94 : ¬ v 94 := u2x1 (d21857 v h) (neg2 b70)
  have b35 : ¬ v 35 := u4x3 (d10460 v h) (neg2 b34) (neg2 b138) (neg2 b91)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  exact u16x16 (d21233 v h) b443 (neg2 b101) (neg2 b87) b291 b339 (neg2 b17) (neg2 b3) b337 b289 (neg2 b29) b81 b35 b21 (neg2 b6) b444 (neg2 b173)

theorem d22089 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 81 ∨ v 291 ∨ v 339 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b70 : v 70 := u3x1 (d15835 v h) b378 b69
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b137 : ¬ v 137 := u2x1 h.g40.c3567 (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d10527 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d17383 v h) (neg2 b70)
  have b94 : ¬ v 94 := u2x1 (d21857 v h) (neg2 b70)
  have b21 : ¬ v 21 := u4x3 (d21988 v h) b137 (neg2 b60) b444
  have b35 : ¬ v 35 := u4x3 (d10460 v h) (neg2 b34) (neg2 b138) (neg2 b91)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  exact u16x16 (d21233 v h) b443 (neg2 b101) (neg2 b87) b291 b339 (neg2 b17) (neg2 b3) b337 b289 (neg2 b29) b81 b35 b21 (neg2 b6) b444 (neg2 b173)

theorem d22090 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 87 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 552 ∨ v 608 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b554 : v 554 := u5x2 (d10478 v h) b25 (neg2 b275) b552 (neg2 b87)
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b30 : v 30 := u3x2 h.g38.c3417 (neg2 b610) (neg2 b353)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  exact u4x4 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34) (neg2 b38)

theorem d22091 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 340 ∨ v 292 ∨ ¬ v 10 ∨ ¬ v 85 ∨ ¬ v 87 ∨ v 19 ∨ ¬ v 173 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b6 : v 6 := u7x5 (d18764 v h) (neg2 b79) (neg2 b93) b19 b340 b292 (neg2 b85)
  have b27 : v 27 := u9x2 (d20888 v h) (neg2 b79) (neg2 b87) b291 b339 b19 (neg2 b101) b444 b443
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d22092 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 79 ∨ ¬ v 10 ∨ ¬ v 8 ∨ v 192 ∨ v 187 ∨ ¬ v 34 ∨ v 194 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d22093 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b508 : v 508 := u6x0 (d22079 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b378 : v 378 := u9x0 (d22089 v h) (neg2 b17) (neg2 b34) b81 b291 b339 (neg2 b173) (neg2 b60) b444
  have b275 : v 275 := u7x0 (d22088 v h) (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b552 : ¬ v 552 := u2x0 (d21844 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b18 : ¬ v 18 := u11x0 (d22090 v h) (neg2 b87) (neg2 b275) (neg2 b17) (neg2 b34) b552 b608 b612 (neg2 b102) (neg2 b101) (neg2 b26)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b103 : ¬ v 103 := u5x0 (d18058 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b104 : ¬ v 104 := u5x0 (d18059 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b100 : ¬ v 100 := u6x0 (d11097 v h) (neg2 b8) (neg2 b10) b243 (neg2 b173) b81
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b79 : ¬ v 79 := u9x0 (d22091 v h) b340 b292 (neg2 b10) (neg2 b85) (neg2 b87) b19 (neg2 b173) b444
  have b6 : ¬ v 6 := u10x0 (d22092 v h) b79 (neg2 b10) (neg2 b8) b192 b187 (neg2 b34) b194 b189 (neg2 b26)
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b27 : v 27 := u5x3 (d18903 v h) b189 b187 b79 b188
  have b35 : v 35 := u5x1 (d18904 v h) b193 b194 b192 b79
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d22094 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 193 ∨ v 79 ∨ v 61 ∨ ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 508 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  exact u3x3 h.g39.c3455 (neg2 b614) (neg2 b335) b35

theorem d22095 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 10 ∨ v 6 ∨ ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b413 : ¬ v 413 := u8x0 (d20942 v h) b4 (neg2 b85) b6 b544 b444 b543 b443
  have b70 : ¬ v 70 := u2x0 (d10527 v h) b138
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b508 : v 508 := u6x0 (d22079 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b378 : v 378 := u9x0 (d22089 v h) (neg2 b17) (neg2 b34) b81 b291 b339 (neg2 b173) (neg2 b60) b444
  have b275 : v 275 := u7x0 (d22088 v h) (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b8 : v 8 := u4x3 (d18830 v h) b414 b413 b411
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b103 : ¬ v 103 := u5x0 (d18058 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b104 : ¬ v 104 := u5x0 (d18059 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b100 : ¬ v 100 := u6x0 (d11097 v h) (neg2 b8) (neg2 b10) b243 (neg2 b173) b81
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b79 : ¬ v 79 := u7x0 (d18764 v h) (neg2 b93) b19 b340 b292 b6 (neg2 b85)
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u13x0 (d22094 v h) b193 b79 b61 (neg2 b8) (neg2 b10) (neg2 b379) (neg2 b378) (neg2 b275) (neg2 b17) (neg2 b508) (neg2 b102) (neg2 b60)
  have b27 : ¬ v 27 := u4x1 h.g5.c428 (neg2 b26) (neg2 b34) (neg2 b35)
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b20 : ¬ v 20 := u4x2 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b23)
  have b21 : ¬ v 21 := u4x2 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b23)
  exact u8x8 (d18134 v h) b335 b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)

theorem d22096 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 6 ∨ ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b414 : v 414 := u9x0 (d22095 v h) (neg2 b10) b6 (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d22097 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 544 ∨ ¬ v 85 ∨ v 6 ∨ v 222 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 612 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ v 543 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b18 : v 18 := u8x7 (d11247 v h) (neg2 b329) b19 b443 b575 (neg2 b93) b576 b444
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  exact u4x4 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18) (neg2 b24)

theorem d22098 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b87 : ¬ v 87 := u7x0 (d22093 v h) (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b275 : v 275 := u7x0 (d22088 v h) (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b508 : v 508 := u6x0 (d22079 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d10527 v h) b138
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u8x0 (d22096 v h) b6 (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b414 : ¬ v 414 := u14x0 (d22097 v h) b544 (neg2 b85) b6 b222 (neg2 b275) (neg2 b17) (neg2 b34) b612 b19 b576 (neg2 b173) b543 b444
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b3 : v 3 := u3x2 h.g24.c2183 (neg2 b413) (neg2 b275)
  have b4 : v 4 := u8x1 (d20942 v h) (neg2 b413) (neg2 b85) b6 b544 b444 b543 b443
  have b18 : v 18 := u8x3 (d13446 v h) (neg2 b281) b576 b444 b443 b575 b19 (neg2 b93)
  exact u4x4 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b17) (neg2 b18)

theorem d22101 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 10 ∨ v 19 ∨ v 576 ∨ ¬ v 93 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : ¬ v 379 := u5x1 (d9913 v h) (neg2 b63) b10 b430 b429
  exact u2x2 h.g29.c2528 b379 (neg2 b58)

theorem d22103 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 222 ∨ v 212 ∨ ¬ v 275 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 291 ∨ v 339 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b323 : ¬ v 323 := u5x1 (d19699 v h) (neg2 b275) b33 b612 b584
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b379 : v 379 := u10x0 (d22087 v h) b21 (neg2 b17) (neg2 b34) b81 b291 b339 (neg2 b173) b69 b444
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b94 : ¬ v 94 := u5x3 (d10483 v h) b25 (neg2 b275) b582 b580
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  exact u7x7 (d19083 v h) b7 b94 (neg2 b18) b20 (neg2 b2) b212 b222

theorem d22104 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b508 : v 508 := u6x0 (d22079 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b543 : ¬ v 543 := u2x0 (d21881 v h) b69
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b275 : v 275 := u7x0 (d22088 v h) (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b378 : v 378 := u9x0 (d22089 v h) (neg2 b17) (neg2 b34) b81 b291 b339 (neg2 b173) (neg2 b60) b444
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b87 : ¬ v 87 := u7x0 (d22093 v h) (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b6 : v 6 := u7x0 (d22098 v h) (neg2 b17) b19 b576 (neg2 b173) (neg2 b60) b444
  have b18 : ¬ v 18 := u11x0 (d22103 v h) b222 b212 (neg2 b275) (neg2 b17) (neg2 b508) b291 b339 (neg2 b173) (neg2 b60) b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b10 : v 10 := u7x1 (d22101 v h) b18 b19 b576 (neg2 b93) (neg2 b60) b444
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b103 : ¬ v 103 := u5x0 (d18058 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b104 : ¬ v 104 := u5x0 (d18059 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b79 : v 79 := u10x1 (d22092 v h) (neg2 b6) (neg2 b10) (neg2 b8) b192 b187 (neg2 b34) b194 b189 (neg2 b26)
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b30 : v 30 := u13x7 (d20830 v h) b19 (neg2 b79) b27 b608 b340 b292 b607 (neg2 b101) b444 b291 b339 b443
  have b21 : ¬ v 21 := u4x0 h.g4.c331 (neg2 b22) (neg2 b29) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34)
  have b20 : v 20 := u9x4 (d21015 v h) (neg2 b8) b61 (neg2 b6) (neg2 b102) b612 (neg2 b10) b21 (neg2 b58)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d22105 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b17 : ¬ v 17 := u6x0 (d22104 v h) b19 b576 (neg2 b173) (neg2 b60) b444
  have b68 : v 68 := u3x1 (d18910 v h) b69 b17
  have b58 : ¬ v 58 := u6x4 (d18236 v h) b17 b19 (neg2 b93) b576 b444
  exact u2x2 h.g7.c614 (neg2 b68) b58

theorem d22106 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 34 ∨ v 17 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 68 ∨ ¬ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 26 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u6x0 (d22034 v h) (neg2 b19) b389 (neg2 b23) b405 (neg2 b68)
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b509 : ¬ v 509 := u5x0 (d22033 v h) (neg2 b19) (neg2 b23) (neg2 b287) (neg2 b311)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b35 : ¬ v 35 := u6x0 (d22021 v h) (neg2 b52) (neg2 b34) (neg2 b2) b389 (neg2 b68)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b33 : v 33 := u3x2 h.g39.c3453 (neg2 b614) (neg2 b323)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b18 : v 18 := u8x7 (d15801 v h) b61 b17 (neg2 b34) b450 b454 (neg2 b376) (neg2 b33)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b44 : ¬ v 44 := u3x1 (d18681 v h) (neg2 b41) (neg2 b33)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  exact u2x2 h.g27.c2352 (neg2 b457) b44

theorem d22107 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 17 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 68 ∨ ¬ v 19 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 26 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b275 : v 275 := u11x0 (d22106 v h) (neg2 b34) b17 (neg2 b378) b59 (neg2 b68) (neg2 b19) b576 (neg2 b173) (neg2 b26) b444
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b39 : ¬ v 39 := u6x3 (d21995 v h) (neg2 b34) b394 (neg2 b2) b406 (neg2 b68)
  have b614 : ¬ v 614 := u3x0 h.g39.c3459 (neg2 b359) b39
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c421 (neg2 b26) (neg2 b33) (neg2 b34)
  have b15 : v 15 := u3x2 h.g23.c2063 (neg2 b374) (neg2 b317)
  have b24 : v 24 := u9x1 (d17736 v h) b375 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c46 (neg2 b15) (neg2 b19) (neg2 b24)
  have b27 : v 27 := u3x2 h.g38.c3414 (neg2 b610) (neg2 b335)
  exact u8x8 (d15198 v h) b323 (neg2 b27) b9 b5 (neg2 b29) (neg2 b379) (neg2 b377) b59

theorem d22108 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b19 : v 19 := u5x0 (d22105 v h) b576 (neg2 b173) (neg2 b60) b444
  have b70 : ¬ v 70 := u2x0 (d21650 v h) (neg2 b19)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b79 : ¬ v 79 := u3x2 (d21527 v h) b69 b17
  have b23 : v 23 := u7x0 (d20936 v h) b17 (neg2 b93) b576 b444 (neg2 b58) b443
  have b34 : ¬ v 34 := u10x0 (d22107 v h) b17 (neg2 b378) b59 (neg2 b68) (neg2 b19) b576 (neg2 b173) (neg2 b26) b444
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b21 : v 21 := u6x4 (d21957 v h) b17 b70 (neg2 b58) b444 b508
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b187 : v 187 := u7x2 (d20032 v h) (neg2 b21) b79 b189 (neg2 b23) (neg2 b19) (neg2 b29)
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  exact u2x2 h.g11.c951 (neg2 b187) b86

theorem d22109 (v : Nat → Prop) (h : Inputs v) : v 614 ∨ ¬ v 275 ∨ ¬ v 21 ∨ v 508 ∨ v 612 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 102 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : ¬ v 614 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b33 : v 33 := u5x1 (d10274 v h) (neg2 b275) b614 b612 (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b299 : ¬ v 299 := u5x1 (d10275 v h) b37 b614 b612 (neg2 b102)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d22113 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 548 ∨ v 508 ∨ ¬ v 58 ∨ ¬ v 19 ∨ v 576 ∨ ¬ v 93 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b347 : ¬ v 347 := u7x0 (d21958 v h) (neg2 b19) (neg2 b58) b576 b548 b444 b21
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  exact u7x7 (d21959 v h) (neg2 b93) (neg2 b375) (neg2 b299) (neg2 b19) b576 b444 b21

theorem d22114 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 328 ∨ ¬ v 21 ∨ ¬ v 137 ∨ ¬ v 17 ∨ ¬ v 68 ∨ ¬ v 19 ∨ ¬ v 173 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b53)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  exact u5x5 (d18816 v h) b90 (neg2 b323) b325 b328 b327

theorem d22115 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 34 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b17 : v 17 := u5x0 (d22108 v h) b576 (neg2 b173) (neg2 b60) b444
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b19 : v 19 := u5x0 (d22105 v h) b576 (neg2 b173) (neg2 b60) b444
  have b70 : ¬ v 70 := u2x0 (d21650 v h) (neg2 b19)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b587 : ¬ v 587 := u2x0 (d21907 v h) b69
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b548 : ¬ v 548 := u3x0 h.g32.c2762 (neg2 b60) b18
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b21 : v 21 := u8x0 (d22113 v h) b548 b508 (neg2 b58) (neg2 b19) b576 (neg2 b93) b444
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b299 : ¬ v 299 := u9x0 (d22114 v h) b328 (neg2 b21) (neg2 b137) (neg2 b17) (neg2 b68) (neg2 b19) (neg2 b173) (neg2 b26)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b614 : v 614 := u9x0 (d22109 v h) (neg2 b275) (neg2 b21) b508 b612 (neg2 b17) (neg2 b19) (neg2 b102) b444
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b445 : v 445 := u8x1 (d17424 v h) (neg2 b614) (neg2 b21) b509 b443 b507 b444 b508
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b588 : ¬ v 588 := u3x0 h.g36.c3182 (neg2 b60) b42
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b48 : ¬ v 48 := u4x3 h.g6.c529 (neg2 b37) (neg2 b40) (neg2 b45)
  have b24 : ¬ v 24 := u4x1 h.g4.c361 (neg2 b21) (neg2 b37) (neg2 b40)
  exact u9x9 (d18985 v h) b48 (neg2 b365) (neg2 b382) b588 (neg2 b287) b24 b292 b89 b587

theorem d22116 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b19 : v 19 := u5x0 (d22105 v h) b576 (neg2 b173) (neg2 b60) b444
  have b70 : ¬ v 70 := u2x0 (d21650 v h) (neg2 b19)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b18 : v 18 := u6x0 (d22115 v h) b34 b576 (neg2 b173) (neg2 b60) b444
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u8x8 (d22113 v h) b21 b548 b508 (neg2 b58) (neg2 b19) b576 (neg2 b93) b444

theorem d22120 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 27 ∨ v 25 ∨ v 18 ∨ v 608 ∨ ¬ v 101 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  exact u5x5 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18 b454

theorem d22122 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 25 ∨ v 18 ∨ v 608 ∨ v 607 ∨ ¬ v 379 ∨ ¬ v 101 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b397 : ¬ v 397 := u7x0 (d22120 v h) b27 b25 b18 b608 (neg2 b101) (neg2 b60)
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  exact u5x5 (d9929 v h) (neg2 b60) (neg2 b376) b453 b18 b454

theorem d22123 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 2 ∨ v 25 ∨ v 580 ∨ v 608 ∨ v 59 ∨ ¬ v 26 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b398 : v 398 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b275 : ¬ v 275 := u7x1 (d19578 v h) b610 b207 b580 b582 b25 b608
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d22124 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 18 ∨ v 580 ∨ v 608 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 101 ∨ ¬ v 60 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b27 : v 27 := u8x0 (d22122 v h) b25 b18 b608 b607 (neg2 b379) (neg2 b101) (neg2 b60)
  have b5 : v 5 := u8x1 (d21468 v h) (neg2 b27) b25 (neg2 b29) b580 b608 b207 (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b398 : ¬ v 398 := u8x0 (d22123 v h) b2 b25 b580 b608 b59 (neg2 b26) b207
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  exact u5x5 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386 b2

theorem d22125 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 25 ∨ ¬ v 137 ∨ ¬ v 34 ∨ ¬ v 68 ∨ ¬ v 102 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b587 : ¬ v 587 := u2x0 (d21907 v h) b69
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b323 : ¬ v 323 := u5x1 (d19699 v h) (neg2 b275) b33 b612 b584
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b41 : ¬ v 41 := u4x2 h.g5.c452 (neg2 b25) (neg2 b29) (neg2 b45)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b588 : ¬ v 588 := u3x0 h.g36.c3182 (neg2 b60) b42
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b39 : ¬ v 39 := u6x3 (d21995 v h) (neg2 b34) b394 (neg2 b2) b406 (neg2 b68)
  have b279 : v 279 := u5x3 (d18882 v h) b89 (neg2 b275) b277 b280
  have b359 : ¬ v 359 := u3x1 h.g39.c3459 (neg2 b614) b39
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  exact u4x4 (d10223 v h) b359 (neg2 b96) b587 b588

theorem d22126 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 34 ∨ ¬ v 378 ∨ v 59 ∨ ¬ v 68 ∨ v 208 ∨ ¬ v 60 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b25 : v 25 := u9x0 (d22124 v h) b18 b580 b608 (neg2 b58) b59 (neg2 b101) (neg2 b60) b207
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b397 : ¬ v 397 := u7x0 (d22125 v h) (neg2 b25) (neg2 b137) (neg2 b34) (neg2 b68) (neg2 b102) (neg2 b60)
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b275 : ¬ v 275 := u5x0 (d19699 v h) (neg2 b323) b33 b612 b584
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b287 : v 287 := u2x1 h.g26.c2339 (neg2 b453)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b35 : v 35 := u5x0 (d10273 v h) (neg2 b287) b614 b612 (neg2 b102)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u6x6 (d22021 v h) (neg2 b35) (neg2 b52) (neg2 b34) (neg2 b2) b389 (neg2 b68)

theorem d22127 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 94 ∨ v 25 ∨ v 33 ∨ ¬ v 18 ∨ ¬ v 34 ∨ v 607 ∨ v 551 ∨ v 59 ∨ v 208 ∨ ¬ v 26 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b398 : v 398 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b2 : v 2 := u8x1 (d22123 v h) (neg2 b398) b25 b580 b608 b59 (neg2 b26) b207
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b305 : ¬ v 305 := u10x0 (d22085 v h) b610 b614 b607 (neg2 b34) b608 b612 (neg2 b102) (neg2 b101) (neg2 b26)
  have b87 : v 87 := u6x0 (d21289 v h) b94 b7 b20 (neg2 b2) (neg2 b18)
  exact u5x5 (d10151 v h) b305 b554 b552 b551 (neg2 b87)

theorem d22128 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 173 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b19 : v 19 := u5x0 (d22105 v h) b576 (neg2 b173) (neg2 b60) b444
  have b70 : ¬ v 70 := u2x0 (d21650 v h) (neg2 b19)
  have b68 : v 68 := u4x1 (d10398 v h) (neg2 b60) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b17 : v 17 := u5x0 (d22108 v h) b576 (neg2 b173) (neg2 b60) b444
  have b34 : v 34 := u5x0 (d22116 v h) b576 (neg2 b173) (neg2 b60) b444
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b18 : v 18 := u8x0 (d22126 v h) (neg2 b34) (neg2 b378) b59 (neg2 b68) b208 (neg2 b60) b207
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b398 : ¬ v 398 := u12x0 (d22127 v h) b94 b25 b33 (neg2 b18) (neg2 b34) b607 b551 b59 b208 (neg2 b26) b207
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b87 : ¬ v 87 := u11x1 (d22090 v h) (neg2 b18) (neg2 b275) (neg2 b17) (neg2 b34) b552 b608 b612 (neg2 b102) (neg2 b101) (neg2 b26)
  have b323 : ¬ v 323 := u5x1 (d19699 v h) (neg2 b275) b33 b612 b584
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  exact u6x6 (d21289 v h) b87 b94 b7 b20 (neg2 b2) (neg2 b18)

theorem d22129 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b18 : v 18 := u3x2 h.g35.c3059 (neg2 b576) (neg2 b60)
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d22130 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 102 ∨ ¬ v 34 ∨ ¬ v 101 ∨ ¬ v 275 ∨ v 608 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b17 : ¬ v 17 := u11x3 (d22090 v h) (neg2 b18) (neg2 b87) (neg2 b275) (neg2 b34) b552 b608 b612 (neg2 b102) (neg2 b101) (neg2 b26)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d22131 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 39 ∨ ¬ v 34 ∨ ¬ v 101 ∨ ¬ v 2 ∨ ¬ v 374 ∨ ¬ v 275 ∨ v 608 ∨ v 25 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b87 : ¬ v 87 := u8x0 (d22130 v h) (neg2 b102) (neg2 b34) (neg2 b101) (neg2 b275) b608 (neg2 b60) b444
  have b94 : v 94 := u6x1 (d21289 v h) b87 b7 b20 (neg2 b2) (neg2 b18)
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  have b614 : ¬ v 614 := u3x0 h.g39.c3459 (neg2 b359) b39
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u3x3 h.g23.c2063 (neg2 b374) (neg2 b317) b15

theorem d22132 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 101 ∨ ¬ v 2 ∨ ¬ v 374 ∨ v 406 ∨ v 394 ∨ ¬ v 275 ∨ v 608 ∨ v 25 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b39 : ¬ v 39 := u6x3 (d21995 v h) (neg2 b34) b394 (neg2 b2) b406 (neg2 b68)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b102 : ¬ v 102 := u11x0 (d22131 v h) b39 (neg2 b34) (neg2 b101) (neg2 b2) (neg2 b374) (neg2 b275) b608 b25 (neg2 b60) b444
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b32 : v 32 := u3x2 h.g35.c3121 (neg2 b582) (neg2 b365)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g5.c433 (neg2 b26) (neg2 b32) (neg2 b34)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b369 : v 369 := u5x1 (d18896 v h) (neg2 b365) b24 b367 (neg2 b86)
  exact u3x3 h.g22.c2013 (neg2 b369) (neg2 b95) b40

theorem d22133 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 509 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b19 : v 19 := u6x2 (d20219 v h) (neg2 b63) b508 b21 (neg2 b58) b444
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u7x7 (d21958 v h) (neg2 b347) (neg2 b19) (neg2 b58) b576 b548 b444 b21

theorem d22134 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 397 ∨ v 608 ∨ v 25 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x0 (d22133 v h) b509 (neg2 b60) b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b552 : ¬ v 552 := u2x0 (d21844 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b42 : ¬ v 42 := u4x2 h.g5.c458 (neg2 b26) (neg2 b29) (neg2 b45)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b2 : v 2 := u5x4 (d9715 v h) (neg2 b60) (neg2 b376) b385 b386
  have b101 : ¬ v 101 := u11x1 (d22132 v h) (neg2 b34) (neg2 b2) (neg2 b374) b406 b394 (neg2 b275) b608 b25 (neg2 b60) b444
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b212 : v 212 := u6x1 (d20740 v h) (neg2 b34) b222 b101 (neg2 b2) (neg2 b18)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b554 : v 554 := u5x2 (d10478 v h) b25 (neg2 b275) b552 (neg2 b87)
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  exact u3x3 h.g32.c2823 (neg2 b554) (neg2 b359) b31

theorem d22135 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 608 ∨ v 25 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x0 (d22133 v h) b509 (neg2 b60) b444
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b323 : v 323 := u6x0 (d22134 v h) (neg2 b397) b608 b25 (neg2 b60) b444
  have b17 : v 17 := u6x0 (d16281 v h) b576 b548 (neg2 b275) (neg2 b323) (neg2 b68)
  have b33 : v 33 := u5x2 (d19699 v h) (neg2 b275) (neg2 b323) b612 b584
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d22136 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 554 ∨ v 582 ∨ v 579 ∨ v 551 ∨ ¬ v 18 ∨ v 222 ∨ ¬ v 26 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b212 : v 212 := u6x1 (d20740 v h) (neg2 b34) b222 b101 (neg2 b2) (neg2 b18)
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b31 : ¬ v 31 := u4x3 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26)
  exact u6x6 (d10155 v h) b31 (neg2 b311) b554 b552 b551 (neg2 b87)

theorem d22137 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 608 ∨ v 25 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b397 : ¬ v 397 := u5x0 (d22135 v h) b608 b25 (neg2 b60) b444
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b50 : ¬ v 50 := u4x2 h.g5.c486 (neg2 b26) (neg2 b29) (neg2 b53)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b28 : ¬ v 28 := u3x0 (d18684 v h) (neg2 b34) (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b2 : v 2 := u8x1 (d22123 v h) (neg2 b398) b25 b580 b608 b59 (neg2 b26) b207
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b101 : v 101 := u11x0 (d22136 v h) (neg2 b2) (neg2 b34) b554 b582 b579 b551 (neg2 b18) b222 (neg2 b26) b207
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b327 : ¬ v 327 := u13x0 (d22084 v h) (neg2 b317) b554 b25 b20 (neg2 b18) b7 (neg2 b2) b592 b591 (neg2 b53) b551 b552
  have b325 : v 325 := u5x2 (d18816 v h) b90 (neg2 b323) b328 b327
  have b1 : v 1 := u3x2 h.g19.c1678 (neg2 b325) (neg2 b58)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d22138 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b22 : ¬ v 22 := u4x2 (d8200 v h) (neg2 b550) (neg2 b375) (neg2 b335)
  exact u5x5 (d10347 v h) b22 (neg2 b353) b445 b443 b444

theorem d22139 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b299 : ¬ v 299 := u3x0 (d22138 v h) (neg2 b60) b444
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x0 (d22133 v h) b509 (neg2 b60) b444
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b25 : v 25 := u5x2 (d22137 v h) (neg2 b34) b608 (neg2 b60) b444
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b275 : ¬ v 275 := u6x4 (d15547 v h) (neg2 b63) b586 b37 b614 b33
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d22140 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr z)
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b69 : ¬ v 69 := u2x1 (d13455 v h) (neg2 b60)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b576 : ¬ v 576 := u2x0 (d22129 v h) (neg2 b60)
  have b173 : ¬ v 173 := u4x1 (d22128 v h) b576 (neg2 b60) b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b18 : v 18 := u3x1 (d21534 v h) b136 (neg2 b86)
  have b299 : ¬ v 299 := u3x0 (d22138 v h) (neg2 b60) b444
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x0 (d22133 v h) b509 (neg2 b60) b444
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b25 : v 25 := u5x2 (d22137 v h) (neg2 b34) b608 (neg2 b60) b444
  have b37 : ¬ v 37 := u4x3 h.g5.c430 (neg2 b26) (neg2 b29) (neg2 b34)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b17 : ¬ v 17 := u4x0 h.g3.c309 (neg2 b18) (neg2 b25) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b445 : v 445 := u3x0 (d22139 v h) (neg2 b60) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10217 v h) b35 (neg2 b287) b586 b584 b583
  have b243 : v 243 := u2x0 (d18795 v h) b102
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d22141 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 37 ∨ v 586 ∨ v 614 ∨ v 583 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10217 v h) b35 (neg2 b287) b586 b584 b583
  have b243 : v 243 := u2x0 (d18795 v h) b102
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d22142 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ v 173 ∨ ¬ v 35 ∨ v 393 ∨ v 389 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b52 : ¬ v 52 := u6x1 (d22021 v h) (neg2 b35) (neg2 b34) (neg2 b2) b389 (neg2 b68)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  exact u2x2 h.g23.c2103 (neg2 b394) b52

theorem d22143 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 86 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr z))
  have b136 : ¬ v 136 := u2x0 (d21825 v h) b2
  have b18 : ¬ v 18 := u3x2 (d21137 v h) b2 b60
  exact u3x3 (d21534 v h) b136 b18 (neg2 b86)

theorem d22144 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 18 ∨ ¬ v 78 ∨ ¬ v 414 ∨ v 333 ∨ v 579 ∨ v 619 ∨ ¬ v 377 ∨ ¬ v 86 ∨ ¬ v 94 ∨ ¬ v 35 ∨ v 59 ∨ ¬ v 508 ∨ ¬ v 375 ∨ ¬ v 287 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b2 : v 2 := u3x0 (d22143 v h) (neg2 b86) b60
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b359 : ¬ v 359 := u5x0 (d7728 v h) (neg2 b414) (neg2 b375) (neg2 b6) (neg2 b5)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b334 : v 334 := u6x5 (d18825 v h) (neg2 b329) b333 b331 b18 (neg2 b86)
  have b27 : v 27 := u6x0 (d10212 v h) (neg2 b287) b582 b579 (neg2 b94) b580
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b620 : v 620 := u5x3 (d10294 v h) b51 (neg2 b287) (neg2 b104) b619
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  exact u4x4 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35) (neg2 b40)

theorem d22145 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 414 ∨ v 425 ∨ v 579 ∨ ¬ v 378 ∨ ¬ v 94 ∨ ¬ v 35 ∨ v 580 ∨ ¬ v 53 ∨ ¬ v 375 ∨ v 393 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b52 : ¬ v 52 := u3x1 (d18675 v h) (neg2 b51) (neg2 b35)
  have b27 : ¬ v 27 := u4x0 h.g5.c491 (neg2 b29) (neg2 b51) (neg2 b53)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b582 : v 582 := u6x2 (d10212 v h) b27 (neg2 b287) b579 (neg2 b94) b580
  have b7 : v 7 := u4x3 (d18801 v h) b394 b393 (neg2 b378)
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  exact u5x5 (d15254 v h) (neg2 b359) (neg2 b8) (neg2 b7) (neg2 b414) (neg2 b375)

theorem d22146 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 35 ∨ v 59 ∨ ¬ v 508 ∨ v 584 ∨ v 612 ∨ v 586 ∨ v 614 ∨ v 583 ∨ ¬ v 53 ∨ ¬ v 375 ∨ v 17 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b173 : ¬ v 173 := u4x0 h.g41.c3891 (neg2 b243) (neg2 b445) (neg2 b508)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b619 : ¬ v 619 := u2x0 (d21898 v h) b69
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b2 : v 2 := u3x0 (d22143 v h) (neg2 b86) b60
  have b34 : ¬ v 34 := u6x1 (d22142 v h) (neg2 b2) b173 (neg2 b35) b393 b389
  have b281 : ¬ v 281 := u7x0 (d19701 v h) b584 b614 b586 b612 b583 b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b137 : ¬ v 137 := u4x0 h.g41.c3724 (neg2 b172) (neg2 b414) (neg2 b445)
  have b136 : v 136 := u4x3 (d18838 v h) b137 b138 b34
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b51 : ¬ v 51 := u12x0 (d22145 v h) (neg2 b414) b425 b579 (neg2 b378) (neg2 b94) (neg2 b35) b580 (neg2 b53) (neg2 b375) b393 (neg2 b287)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b18 : v 18 := u16x1 (d22144 v h) b51 (neg2 b78) (neg2 b414) b333 b579 b619 (neg2 b377) (neg2 b86) (neg2 b94) (neg2 b35) b59 (neg2 b508) (neg2 b375) (neg2 b287) b60
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b20 : v 20 := u4x1 (d21437 v h) b17 b60 (neg2 b18)
  have b21 : ¬ v 21 := u7x0 (d16167 v h) (neg2 b2) b275 (neg2 b63) (neg2 b20) (neg2 b68) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  exact u11x11 (d19922 v h) b21 (neg2 b63) b19 (neg2 b20) (neg2 b18) (neg2 b86) b444 b17 b373 (neg2 b378) (neg2 b58)

theorem d22148 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 378 ∨ ¬ v 86 ∨ ¬ v 24 ∨ ¬ v 317 ∨ ¬ v 35 ∨ v 59 ∨ v 37 ∨ v 558 ∨ v 586 ∨ v 33 ∨ v 550 ∨ ¬ v 379 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b555 : ¬ v 555 := u2x0 (d8440 v h) b33
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b40 : ¬ v 40 := u3x1 (d18666 v h) (neg2 b24) (neg2 b20)
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b88 : ¬ v 88 := u6x5 (d10162 v h) b40 (neg2 b317) b558 b556 b555
  have b95 : ¬ v 95 := u6x3 (d10222 v h) b40 (neg2 b317) b586 b584 b583
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b7 : v 7 := u10x6 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b59 b33 (neg2 b20)
  exact u7x7 (d17449 v h) (neg2 b20) b247 (neg2 b24) b248 (neg2 b58) (neg2 b21) (neg2 b7)

theorem d22149 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 37 ∨ v 558 ∨ v 586 ∨ v 614 ∨ v 33 ∨ v 550 ∨ v 17 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b299 : ¬ v 299 := u6x0 (d19698 v h) b586 b583 b37 (neg2 b63) b614
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b59 : ¬ v 59 := u4x3 (d11740 v h) b33 b347 b509
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b35 : v 35 := u6x0 (d22141 v h) b37 b586 b614 b583 (neg2 b287)
  have b243 : ¬ v 243 := u14x0 (d22146 v h) (neg2 b35) b59 (neg2 b508) b584 b612 b586 b614 b583 (neg2 b53) (neg2 b375) b17 (neg2 b445) b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b69 : ¬ v 69 := u2x0 (d21616 v h) (neg2 b86)
  have b68 : v 68 := u3x0 (d21531 v h) b17 (neg2 b86)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b20 : ¬ v 20 := u15x0 (d22148 v h) (neg2 b58) (neg2 b378) (neg2 b86) (neg2 b24) (neg2 b317) (neg2 b35) b59 b37 b558 b586 b33 b550 (neg2 b379) (neg2 b287)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  exact u7x7 (d17486 v h) b614 (neg2 b22) (neg2 b19) (neg2 b305) (neg2 b287) (neg2 b102) b612

theorem d22150 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 58 ∨ ¬ v 93 ∨ ¬ v 102 ∨ ¬ v 35 ∨ ¬ v 508 ∨ v 612 ∨ v 614 ∨ v 578 ∨ v 17 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b18 : ¬ v 18 := u4x3 (d21473 v h) (neg2 b508) b20 b60
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b23 : v 23 := u8x0 (d20440 v h) (neg2 b93) b17 b60 (neg2 b58) b576 b444 b18
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d22151 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 93 ∨ ¬ v 24 ∨ ¬ v 102 ∨ ¬ v 35 ∨ v 59 ∨ ¬ v 508 ∨ v 37 ∨ v 558 ∨ v 586 ∨ v 614 ∨ v 33 ∨ v 578 ∨ v 17 ∨ ¬ v 379 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b555 : ¬ v 555 := u2x0 (d8440 v h) b33
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b20 : v 20 := u11x0 (d22150 v h) (neg2 b58) (neg2 b93) (neg2 b102) (neg2 b35) (neg2 b508) b612 b614 b578 b17 b444
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b40 : ¬ v 40 := u3x1 (d18666 v h) (neg2 b24) (neg2 b20)
  have b576 : v 576 := u6x3 (d18236 v h) b17 b19 (neg2 b93) (neg2 b58) b444
  have b88 : ¬ v 88 := u6x5 (d10162 v h) b40 (neg2 b317) b558 b556 b555
  have b95 : ¬ v 95 := u6x3 (d10222 v h) b40 (neg2 b317) b586 b584 b583
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b7 : v 7 := u10x6 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b59 b33 (neg2 b20)
  exact u7x7 (d17449 v h) (neg2 b20) b247 (neg2 b24) b248 (neg2 b58) (neg2 b21) (neg2 b7)

theorem d22152 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 558 ∨ v 586 ∨ v 614 ∨ v 33 ∨ v 550 ∨ v 578 ∨ v 17 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b299 : ¬ v 299 := u6x0 (d19698 v h) b586 b583 b37 (neg2 b63) b614
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b59 : ¬ v 59 := u4x3 (d11740 v h) b33 b347 b509
  have b35 : v 35 := u6x0 (d22141 v h) b37 b586 b614 b583 (neg2 b287)
  have b243 : ¬ v 243 := u14x0 (d22146 v h) (neg2 b35) b59 (neg2 b508) b584 b612 b586 b614 b583 (neg2 b53) (neg2 b375) b17 (neg2 b445) b444
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b86 : ¬ v 86 := u11x0 (d22149 v h) b37 b558 b586 b614 b33 b550 b17 (neg2 b379) (neg2 b445) b444
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : ¬ v 58 := u16x0 (d22151 v h) (neg2 b93) (neg2 b24) (neg2 b102) (neg2 b35) b59 (neg2 b508) b37 b558 b586 b614 b33 b578 b17 (neg2 b379) b444
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b136 : ¬ v 136 := u2x0 (d21824 v h) b68
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b21 : ¬ v 21 := u4x1 (d19384 v h) b33 b18 (neg2 b69)
  have b411 : ¬ v 411 := u4x3 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b375)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b23 : v 23 := u9x2 (d20429 v h) (neg2 b93) b578 b60 b411 b575 b576 b444 b18
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b39 : ¬ v 39 := u4x3 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35)
  exact u5x5 (d10277 v h) b39 (neg2 b311) b614 b612 (neg2 b102)

theorem d22153 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 53 ∨ v 393 ∨ ¬ v 323 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b52 : ¬ v 52 := u3x2 (d18672 v h) (neg2 b53) (neg2 b37)
  have b592 : ¬ v 592 := u2x0 (d18707 v h) b52
  have b620 : ¬ v 620 := u2x0 (d18700 v h) b52
  have b564 : ¬ v 564 := u2x0 (d18696 v h) b52
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b27 : ¬ v 27 := u4x0 h.g5.c435 (neg2 b29) (neg2 b35) (neg2 b37)
  have b51 : ¬ v 51 := u4x2 h.g6.c547 (neg2 b35) (neg2 b37) (neg2 b53)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b619 : ¬ v 619 := u3x0 h.g39.c3513 (neg2 b377) b51
  have b563 : ¬ v 563 := u3x0 h.g33.c2919 (neg2 b377) b51
  have b591 : ¬ v 591 := u3x0 h.g36.c3216 (neg2 b377) b51
  have b104 : ¬ v 104 := u5x2 (d10294 v h) b51 (neg2 b287) b620 b619
  have b90 : ¬ v 90 := u5x2 (d10180 v h) b51 (neg2 b287) b564 b563
  have b97 : ¬ v 97 := u5x2 (d10236 v h) b51 (neg2 b287) b592 b591
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b325 : v 325 := u5x2 (d18816 v h) b90 (neg2 b323) b328 b327
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b59 : ¬ v 59 := u2x1 h.g19.c1677 (neg2 b325)
  have b378 : v 378 := u2x0 h.g27.c2408 (neg2 b83)
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b7 : v 7 := u4x3 (d18801 v h) b394 b393 (neg2 b378)
  exact u3x3 (d18652 v h) (neg2 b35) (neg2 b5) (neg2 b7)

theorem d22154 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 17 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b37 : v 37 := u11x0 (d22152 v h) b558 b586 b614 b33 b550 b578 b17 (neg2 b379) (neg2 b445) b444
  have b35 : ¬ v 35 := u6x0 (d22153 v h) (neg2 b37) (neg2 b53) b393 (neg2 b323) (neg2 b287)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b584 : v 584 := u6x4 (d10217 v h) b35 (neg2 b287) b586 (neg2 b95) b583
  have b65 : v 65 := u2x1 h.g36.c3138 (neg2 b584)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  exact u4x4 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d22155 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 458 ∨ v 426 ∨ ¬ v 37 ∨ v 457 ∨ v 425 ∨ ¬ v 508 ∨ v 35 ∨ ¬ v 445 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inl z))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b173 : ¬ v 173 := u4x0 h.g41.c3891 (neg2 b243) (neg2 b445) (neg2 b508)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b20 : v 20 := u4x2 (d18769 v h) b457 b458 (neg2 b378)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b10 : ¬ v 10 := u3x2 (d18731 v h) (neg2 b37) (neg2 b8)
  have b21 : ¬ v 21 := u3x1 (d18667 v h) (neg2 b37) (neg2 b20)
  exact u8x8 (d18631 v h) b81 (neg2 b8) b21 b102 b252 b257 (neg2 b20) b10

theorem d22156 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 35 ∨ v 17 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b33 : v 33 := u6x0 (d22154 v h) b17 (neg2 b323) (neg2 b379) (neg2 b445) b444
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b44 : ¬ v 44 := u3x1 (d18681 v h) (neg2 b41) (neg2 b33)
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b25 : ¬ v 25 := u4x0 h.g5.c424 (neg2 b29) (neg2 b33) (neg2 b37)
  have b52 : ¬ v 52 := u3x2 (d18672 v h) (neg2 b53) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g6.c508 (neg2 b33) (neg2 b37) (neg2 b41)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  have b102 : v 102 := u9x0 (d22155 v h) b458 b426 (neg2 b37) b457 b425 (neg2 b508) b35 (neg2 b445)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b21 : v 21 := u5x2 (d9937 v h) (neg2 b63) (neg2 b379) b461 b462
  have b20 : ¬ v 20 := u3x2 (d18667 v h) (neg2 b37) (neg2 b21)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b378 : ¬ v 378 := u4x3 (d18769 v h) b457 b458 b20
  have b19 : v 19 := u8x2 (d18996 v h) b550 (neg2 b287) b548 b578 b576 b547 b575
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : ¬ v 101 := u6x4 (d10268 v h) b27 (neg2 b287) b610 b608 b607
  exact u3x3 (d18930 v h) b101 b208 b207

theorem d22157 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 454 ∨ ¬ v 614 ∨ v 61 ∨ ¬ v 33 ∨ ¬ v 375 ∨ v 17 ∨ v 450 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d22158 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 378 ∨ v 454 ∨ ¬ v 614 ∨ v 61 ∨ ¬ v 33 ∨ v 17 ∨ v 450 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b44 : ¬ v 44 := u3x1 (d18681 v h) (neg2 b41) (neg2 b33)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  exact u2x2 h.g25.c2227 (neg2 b426) b329

theorem d22159 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 411 ∨ v 454 ∨ ¬ v 614 ∨ v 61 ∨ ¬ v 33 ∨ v 17 ∨ v 450 ∨ ¬ v 445 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d22160 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 53 ∨ ¬ v 375 ∨ v 17 ∨ v 450 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b44 : ¬ v 44 := u3x1 (d18681 v h) (neg2 b41) (neg2 b33)
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b378 : v 378 := u9x0 (d22157 v h) b454 (neg2 b614) b61 (neg2 b33) (neg2 b375) b17 b450 b60
  have b20 : v 20 := u4x2 (d18769 v h) b457 b458 (neg2 b378)
  have b58 : v 58 := u9x0 (d22158 v h) (neg2 b378) b454 (neg2 b614) b61 (neg2 b33) b17 b450 b60
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : v 18 := u10x0 (d22159 v h) b411 b454 (neg2 b614) b61 (neg2 b33) b17 b450 (neg2 b445) b60
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b8 : v 8 := u4x3 (d18768 v h) b425 b426 (neg2 b378)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  exact u9x9 (d20585 v h) b19 b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444

theorem d22161 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 378 ∨ v 59 ∨ v 102 ∨ ¬ v 508 ∨ v 35 ∨ ¬ v 53 ∨ v 393 ∨ v 385 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b21 : v 21 := u7x3 (d21302 v h) b102 b35 (neg2 b508) b444 b60 (neg2 b18)
  exact u9x9 (d17613 v h) (neg2 b53) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)

theorem d22162 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 17 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b33 : v 33 := u6x0 (d22154 v h) b17 (neg2 b323) (neg2 b379) (neg2 b445) b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b44 : ¬ v 44 := u3x1 (d18681 v h) (neg2 b41) (neg2 b33)
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b37 : ¬ v 37 := u7x0 (d22156 v h) b35 b17 (neg2 b323) (neg2 b379) (neg2 b445) b444
  have b614 : ¬ v 614 := u9x0 (d22160 v h) b35 (neg2 b33) (neg2 b53) (neg2 b375) b17 b450 (neg2 b445) b444
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  have b586 : v 586 := u6x2 (d22141 v h) b35 b37 b614 b583 (neg2 b287)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b335 : ¬ v 335 := u3x1 h.g36.c3158 (neg2 b586) b35
  have b173 : ¬ v 173 := u4x0 h.g41.c3891 (neg2 b243) (neg2 b445) (neg2 b508)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b68 : v 68 := u2x1 (d21147 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b20 : v 20 := u4x2 (d18769 v h) b457 b458 (neg2 b378)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : ¬ v 18 := u11x0 (d22161 v h) (neg2 b20) (neg2 b378) b59 b102 (neg2 b508) b35 (neg2 b53) b393 b385 b444
  have b34 : ¬ v 34 := u8x2 (d15801 v h) b61 b17 b450 b454 (neg2 b376) (neg2 b33) b18
  have b136 : v 136 := u3x0 (d21534 v h) b18 (neg2 b86)
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d22163 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 281 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 70 ∨ ¬ v 323 ∨ ¬ v 287 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b377 : ¬ v 377 := u7x5 (d19418 v h) b281 b60 b6 (neg2 b378) b8 (neg2 b35)
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b51 : ¬ v 51 := u3x0 (d18675 v h) (neg2 b52) (neg2 b35)
  have b49 : ¬ v 49 := u3x0 (d18670 v h) (neg2 b52) (neg2 b33)
  have b327 : ¬ v 327 := u2x0 (d21849 v h) b68
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b328 : v 328 := u6x5 (d19117 v h) (neg2 b323) b325 (neg2 b69) b327 (neg2 b137)
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  exact u5x5 (d10294 v h) b51 (neg2 b287) (neg2 b104) b620 b619

theorem d22164 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 17 ∨ ¬ v 323 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b70 : ¬ v 70 := u2x0 (d9094 v h) b17
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b378 : ¬ v 378 := u8x0 (d22163 v h) b281 (neg2 b35) (neg2 b33) b70 (neg2 b323) (neg2 b287) b60
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b86 : ¬ v 86 := u2x1 (d21616 v h) (neg2 b69)
  have b327 : ¬ v 327 := u2x1 (d21826 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b328 : v 328 := u6x5 (d19117 v h) (neg2 b323) b325 (neg2 b69) b327 (neg2 b137)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b25 : v 25 := u3x2 h.g19.c1702 (neg2 b328) (neg2 b101)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b28 : ¬ v 28 := u3x0 (d18724 v h) (neg2 b25) (neg2 b33)
  have b608 : v 608 := u13x11 (d21162 v h) b27 b544 b79 (neg2 b85) b187 b182 b136 b6 b189 b184 b444 b60
  exact u2x2 (d18661 v h) (neg2 b608) b28

theorem d22165 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b33 : v 33 := u6x0 (d22154 v h) b17 (neg2 b323) (neg2 b379) (neg2 b445) b444
  have b35 : v 35 := u6x0 (d22162 v h) b17 (neg2 b323) (neg2 b379) (neg2 b445) b444
  have b18 : v 18 := u7x0 (d22164 v h) (neg2 b35) (neg2 b33) b17 (neg2 b323) (neg2 b445) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b20 : v 20 := u4x1 (d21437 v h) b17 b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b21 : v 21 := u9x3 (d20585 v h) b19 b17 (neg2 b18) (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u4x4 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52) (neg2 b53)

theorem d22166 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 287 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b68 : v 68 := u4x0 (d21474 v h) b20 b60 (neg2 b18)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  exact u5x5 (d21503 v h) (neg2 b5) (neg2 b6) b20 b60 (neg2 b18)

theorem d22167 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 17 ∨ v 418 ∨ ¬ v 287 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b51 : v 51 := u5x0 (d22166 v h) b20 (neg2 b18) (neg2 b287) b60
  have b52 : ¬ v 52 := u3x1 (d18675 v h) (neg2 b51) (neg2 b35)
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b41 : ¬ v 41 := u3x0 (d18681 v h) (neg2 b44) (neg2 b33)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b422 : v 422 := u7x3 (d22016 v h) (neg2 b35) (neg2 b44) (neg2 b3) (neg2 b33) b60 (neg2 b377)
  have b281 : v 281 := u8x0 (d19298 v h) (neg2 b3) b60 (neg2 b378) (neg2 b35) (neg2 b33) b8 (neg2 b377)
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d22168 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 33 ∨ ¬ v 35 ∨ v 583 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b275 : ¬ v 275 := u4x1 (d16199 v h) b33 (neg2 b323) b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b37 : v 37 := u6x4 (d19964 v h) (neg2 b299) (neg2 b323) (neg2 b63) b33 b583
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b53 : ¬ v 53 := u6x2 (d22153 v h) (neg2 b35) (neg2 b37) b393 (neg2 b323) (neg2 b287)
  exact u2x2 h.g24.c2114 (neg2 b398) b53

theorem d22169 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 508 ∨ v 33 ∨ ¬ v 323 ∨ ¬ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b584 : v 584 := u5x4 (d19699 v h) (neg2 b275) (neg2 b323) b33 b612
  have b37 : v 37 := u6x3 (d9495 v h) (neg2 b323) (neg2 b275) b33 b9 (neg2 b379)
  have b65 : v 65 := u2x1 h.g36.c3138 (neg2 b584)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  exact u4x4 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d22170 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 17 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b33 : ¬ v 33 := u7x0 (d22167 v h) (neg2 b18) (neg2 b35) (neg2 b17) b418 (neg2 b287) b60
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b508 : v 508 := u7x0 (d22168 v h) b33 (neg2 b35) b583 (neg2 b323) (neg2 b379) (neg2 b287)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b275 : ¬ v 275 := u5x0 (d22169 v h) (neg2 b508) b33 (neg2 b323) (neg2 b379)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b37 : ¬ v 37 := u3x1 (d18672 v h) (neg2 b53) (neg2 b52)
  have b24 : ¬ v 24 := u8x0 (d17527 v h) (neg2 b2) (neg2 b18) (neg2 b52) b409 b59 (neg2 b382) (neg2 b20)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b317 : ¬ v 317 := u3x1 h.g26.c2315 (neg2 b445) b24
  have b102 : ¬ v 102 := u4x3 (d10271 v h) b317 b614 b612
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b55 : ¬ v 55 := u4x3 h.g5.c413 (neg2 b20) (neg2 b23) (neg2 b52)
  have b406 : v 406 := u5x2 (d9724 v h) b59 (neg2 b381) b405 b13
  exact u2x2 h.g24.c2136 (neg2 b406) b55

theorem d22171 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 53 ∨ v 550 ∨ v 578 ∨ ¬ v 3 ∨ v 425 ∨ ¬ v 378 ∨ ¬ v 35 ∨ ¬ v 17 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  exact u8x8 (d18996 v h) b550 (neg2 b287) b19 b548 b578 b576 b547 b575

theorem d22172 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 17 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b18 : ¬ v 18 := u7x0 (d22170 v h) (neg2 b35) (neg2 b17) (neg2 b323) (neg2 b379) (neg2 b445) b60
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b33 : ¬ v 33 := u8x3 (d22163 v h) (neg2 b378) b281 (neg2 b35) b70 (neg2 b323) (neg2 b287) b60
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b508 : v 508 := u7x0 (d22168 v h) b33 (neg2 b35) b583 (neg2 b323) (neg2 b379) (neg2 b287)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b275 : ¬ v 275 := u5x0 (d22169 v h) (neg2 b508) b33 (neg2 b323) (neg2 b379)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b2 : v 2 := u3x2 h.g23.c2065 (neg2 b375) (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b20 : ¬ v 20 := u10x0 (d22171 v h) (neg2 b53) b550 b578 (neg2 b3) b425 (neg2 b378) (neg2 b35) (neg2 b17) (neg2 b287)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b19 : v 19 := u8x2 (d18996 v h) b550 (neg2 b287) b548 b578 b576 b547 b575
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b52 : ¬ v 52 := u3x1 (d18675 v h) (neg2 b51) (neg2 b35)
  have b27 : ¬ v 27 := u4x0 h.g5.c491 (neg2 b29) (neg2 b51) (neg2 b53)
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b7 : v 7 := u4x3 (d18801 v h) b394 b393 (neg2 b378)
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  exact u2x2 h.g26.c2341 (neg2 b453) b42

theorem d22173 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 44 ∨ v 462 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 329 ∨ v 18 ∨ v 35 ∨ v 583 ∨ ¬ v 379 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b27 : ¬ v 27 := u4x0 h.g5.c491 (neg2 b29) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b51) (neg2 b53)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b461 : v 461 := u5x3 (d9937 v h) (neg2 b63) (neg2 b379) b21 b462
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b37 : ¬ v 37 := u3x1 (d18688 v h) (neg2 b44) (neg2 b45)
  have b34 : ¬ v 34 := u3x2 (d18682 v h) (neg2 b42) (neg2 b44)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  exact u6x6 (d22141 v h) b35 b37 b586 b614 b583 (neg2 b287)

theorem d22174 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 414 ∨ ¬ v 3 ∨ v 18 ∨ v 35 ∨ ¬ v 17 ∨ ¬ v 379 ∨ ¬ v 287 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b19 : v 19 := u8x2 (d18996 v h) b550 (neg2 b287) b548 b578 b576 b547 b575
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b53 : ¬ v 53 := u11x0 (d22173 v h) (neg2 b44) b462 (neg2 b51) (neg2 b19) (neg2 b329) b18 b35 b583 (neg2 b379) (neg2 b287)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b564 : ¬ v 564 := u3x0 h.g33.c2930 (neg2 b63) b53
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b333 : v 333 := u7x5 (d19702 v h) b49 (neg2 b275) b620 b331 (neg2 b329) b564
  exact u2x2 h.g19.c1736 (neg2 b333) b97

theorem d22175 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 17 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b35 : ¬ v 35 := u6x0 (d22172 v h) (neg2 b17) (neg2 b323) (neg2 b379) (neg2 b445) b60
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u4x0 (d10605 v h) b413 b60 (neg2 b323)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b20 : v 20 := u9x0 (d22174 v h) (neg2 b414) (neg2 b3) b18 b35 (neg2 b17) (neg2 b379) (neg2 b287) b60
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b508 : v 508 := u4x3 (d10463 v h) (neg2 b323) b33 b509
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  have b37 : v 37 := u6x1 (d22141 v h) b35 b586 b614 b583 (neg2 b287)
  have b275 : ¬ v 275 := u5x0 (d22169 v h) (neg2 b508) b33 (neg2 b323) (neg2 b379)
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b53 : ¬ v 53 := u3x0 (d18672 v h) (neg2 b37) (neg2 b52)
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  exact u2x2 h.g24.c2114 (neg2 b398) b53

theorem d22177 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 18 ∨ v 35 ∨ ¬ v 17 ∨ ¬ v 287 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  exact u6x6 (d22141 v h) b35 b37 b586 b614 b583 (neg2 b287)

theorem d22178 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b17 : v 17 := u5x0 (d22165 v h) (neg2 b323) (neg2 b379) (neg2 b445) b444
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b35 : ¬ v 35 := u6x0 (d22172 v h) (neg2 b17) (neg2 b323) (neg2 b379) (neg2 b445) b60
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b18 : v 18 := u6x0 (d22175 v h) (neg2 b17) (neg2 b323) (neg2 b379) (neg2 b445) b60
  have b33 : ¬ v 33 := u6x0 (d22177 v h) (neg2 b18) b35 (neg2 b17) (neg2 b287) b60
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b508 : v 508 := u4x3 (d10463 v h) (neg2 b323) b33 b509
  have b37 : v 37 := u6x1 (d22141 v h) b35 b586 b614 b583 (neg2 b287)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b20 : v 20 := u4x1 (d21473 v h) (neg2 b508) b60 (neg2 b18)
  have b21 : ¬ v 21 := u3x1 (d18667 v h) (neg2 b37) (neg2 b20)
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  exact u7x7 (d21302 v h) b102 b35 (neg2 b508) b21 b444 b60 (neg2 b18)

theorem d22179 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 508 ∨ ¬ v 20 ∨ v 35 ∨ ¬ v 17 ∨ ¬ v 275 ∨ v 398 ∨ v 394 ∨ v 386 ∨ ¬ v 379 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b21 : ¬ v 21 := u10x5 (d17598 v h) (neg2 b379) (neg2 b18) b394 b386 b398 b59 (neg2 b376) (neg2 b378) (neg2 b20)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b102 : v 102 := u7x0 (d21302 v h) b35 (neg2 b508) b21 b444 b60 (neg2 b18)
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : ¬ v 3 := u8x2 (d19879 v h) b329 (neg2 b44) (neg2 b20) (neg2 b17) b81 (neg2 b58) b60
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d22180 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 20 ∨ v 35 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b323 : ¬ v 323 := u4x0 (d22178 v h) (neg2 b379) (neg2 b445) b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b552 : ¬ v 552 := u2x0 (d21844 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b18 : ¬ v 18 := u11x0 (d22179 v h) (neg2 b508) (neg2 b20) b35 (neg2 b17) (neg2 b275) b398 b394 b386 (neg2 b379) b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b26 : ¬ v 26 := u4x0 h.g5.c458 (neg2 b29) (neg2 b42) (neg2 b45)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b25 : v 25 := u8x7 (d17523 v h) (neg2 b275) b608 b552 b580 b610 b554 b582
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u8x2 (d18996 v h) b550 (neg2 b287) b548 b578 b576 b547 b575
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b94 : ¬ v 94 := u6x4 (d10212 v h) b27 (neg2 b287) b582 b579 b580
  have b101 : ¬ v 101 := u6x4 (d10268 v h) b27 (neg2 b287) b610 b608 b607
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u3x3 (d18930 v h) b101 b208 b207

theorem d22181 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 20 ∨ v 35 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b323 : ¬ v 323 := u4x0 (d22178 v h) (neg2 b379) (neg2 b445) b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : ¬ v 508 := u6x0 (d22180 v h) (neg2 b20) b35 (neg2 b379) (neg2 b445) b444
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  have b37 : v 37 := u6x1 (d22141 v h) b35 b586 b614 b583 (neg2 b287)
  have b21 : ¬ v 21 := u3x1 (d18667 v h) (neg2 b37) (neg2 b20)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b19 : v 19 := u6x2 (d20219 v h) (neg2 b63) b508 b21 (neg2 b58) b444
  exact u7x7 (d21958 v h) (neg2 b347) (neg2 b19) (neg2 b58) b576 b548 b444 b21

theorem d22182 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 35 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b323 : ¬ v 323 := u4x0 (d22178 v h) (neg2 b379) (neg2 b445) b444
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b508 : ¬ v 508 := u6x0 (d22180 v h) (neg2 b20) b35 (neg2 b379) (neg2 b445) b444
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b18 : v 18 := u6x0 (d22181 v h) (neg2 b20) b35 (neg2 b379) (neg2 b445) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b21 : v 21 := u9x4 (d17335 v h) (neg2 b58) (neg2 b374) (neg2 b347) (neg2 b18) (neg2 b2) (neg2 b20) (neg2 b378) b444
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d22183 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 508 ∨ v 20 ∨ v 35 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 275 ∨ ¬ v 287 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b33 : ¬ v 33 := u6x0 (d22177 v h) (neg2 b18) b35 (neg2 b17) (neg2 b287) b60
  have b21 : v 21 := u4x0 (d21435 v h) b20 b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x1 (d21503 v h) (neg2 b5) b20 b60 (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  exact u9x9 (d16207 v h) b33 (neg2 b21) (neg2 b63) (neg2 b275) b508 (neg2 b414) (neg2 b329) b507 (neg2 b18)

theorem d22184 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 20 ∨ v 35 ∨ ¬ v 45 ∨ ¬ v 5 ∨ ¬ v 275 ∨ v 509 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b583 : ¬ v 583 := u2x0 (d21916 v h) b69
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b18 : ¬ v 18 := u9x0 (d22183 v h) b508 b20 b35 (neg2 b17) (neg2 b5) (neg2 b275) (neg2 b287) b60
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b457 : v 457 := u4x0 (d18769 v h) b458 b20 (neg2 b378)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b37 : ¬ v 37 := u3x1 (d18688 v h) (neg2 b44) (neg2 b45)
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b586 : ¬ v 586 := u6x0 (d15577 v h) b509 (neg2 b414) b508 (neg2 b10) b507
  exact u6x6 (d22141 v h) b35 b37 b586 b614 b583 (neg2 b287)

theorem d22185 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b376 : v 376 := u1x0 (d21821 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b323 : ¬ v 323 := u4x0 (d22178 v h) (neg2 b379) (neg2 b445) b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b20 : ¬ v 20 := u5x0 (d22182 v h) b35 (neg2 b379) (neg2 b445) b444
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b508 : v 508 := u10x0 (d22184 v h) b20 b35 (neg2 b45) (neg2 b5) (neg2 b275) b509 (neg2 b379) (neg2 b445) b60
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b580 : ¬ v 580 := u2x0 (d20745 v h) (neg2 b508)
  have b552 : ¬ v 552 := u2x0 (d21844 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b18 : ¬ v 18 := u4x3 (d21473 v h) (neg2 b508) b20 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b3 : ¬ v 3 := u9x2 (d22174 v h) b20 (neg2 b414) b18 b35 (neg2 b17) (neg2 b379) (neg2 b287) b60
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b136 : ¬ v 136 := u2x0 (d21823 v h) b3
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b19 : v 19 := u8x2 (d18996 v h) b550 (neg2 b287) b548 b578 b576 b547 b575
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b172 : ¬ v 172 := u4x1 h.g41.c3724 (neg2 b137) (neg2 b414) (neg2 b445)
  have b51 : ¬ v 51 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b49)
  have b26 : ¬ v 26 := u4x0 h.g5.c458 (neg2 b29) (neg2 b42) (neg2 b45)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b25 : v 25 := u8x7 (d17523 v h) (neg2 b275) b608 b552 b580 b610 b554 b582
  have b94 : v 94 := u6x0 (d20355 v h) b87 (neg2 b19) (neg2 b5) b20 (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d22186 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b323 : ¬ v 323 := u4x0 (d22178 v h) (neg2 b379) (neg2 b445) b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b19 : v 19 := u8x2 (d18996 v h) b550 (neg2 b287) b548 b578 b576 b547 b575
  have b305 : ¬ v 305 := u4x0 (d17478 v h) (neg2 b374) (neg2 b19) (neg2 b445)
  have b86 : ¬ v 86 := u5x1 (d10143 v h) b305 b548 b547 b550
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b23 : v 23 := u9x2 (d20429 v h) (neg2 b93) b578 b60 b411 b575 b576 b444 b18
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  exact u6x6 (d22034 v h) b323 (neg2 b19) b389 (neg2 b23) b405 (neg2 b68)

theorem d22187 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b35 : v 35 := u4x0 (d22185 v h) (neg2 b379) (neg2 b445) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b323 : ¬ v 323 := u4x0 (d22178 v h) (neg2 b379) (neg2 b445) b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b18 : v 18 := u5x0 (d22186 v h) b20 (neg2 b379) (neg2 b445) b444
  have b58 : v 58 := u3x0 (d21272 v h) b60 (neg2 b18)
  have b2 : v 2 := u3x0 (d21137 v h) b60 (neg2 b18)
  have b508 : ¬ v 508 := u4x0 (d21473 v h) b20 b60 (neg2 b18)
  have b6 : ¬ v 6 := u5x1 (d21503 v h) (neg2 b5) b20 b60 (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  exact u2x2 h.g25.c2216 (neg2 b422) b329

theorem d22188 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 33 ∨ v 19 ∨ ¬ v 20 ∨ ¬ v 275 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b547 : ¬ v 547 := u1x0 (d21701 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b21 : v 21 := u7x6 (d17343 v h) (neg2 b63) b19 (neg2 b287) b547 b575 (neg2 b347)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  exact u6x6 (d15547 v h) (neg2 b63) b586 b37 b614 (neg2 b275) b33

theorem d22189 (v : Nat → Prop) (h : Inputs v) : v 614 ∨ ¬ v 508 ∨ ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 45 ∨ ¬ v 374 ∨ v 394 ∨ ¬ v 445 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : ¬ v 614 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b102 : ¬ v 102 := u5x4 (d10274 v h) (neg2 b275) b33 b614 b612
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b138 : ¬ v 138 := u2x0 (d18981 v h) (neg2 b243)
  have b70 : ¬ v 70 := u4x0 h.g40.c3691 (neg2 b243) (neg2 b374) (neg2 b508)
  have b173 : ¬ v 173 := u4x0 h.g41.c3891 (neg2 b243) (neg2 b445) (neg2 b508)
  have b68 : v 68 := u4x1 (d10549 v h) (neg2 b63) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b2 : v 2 := u7x0 (d16146 v h) (neg2 b172) b138 (neg2 b374) (neg2 b445) (neg2 b58) b60
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u3x1 (d18688 v h) (neg2 b44) (neg2 b45)
  have b586 : v 586 := u6x1 (d15547 v h) (neg2 b63) b37 b614 (neg2 b275) b33
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : ¬ v 3 := u8x2 (d19879 v h) b329 (neg2 b44) (neg2 b20) (neg2 b17) b81 (neg2 b58) b60
  exact u4x4 (d9728 v h) b60 b3 b418 b417

theorem d22190 (v : Nat → Prop) (h : Inputs v) : ¬ v 586 ∨ v 556 ∨ ¬ v 614 ∨ v 81 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b586 : v 586 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b40 : v 40 := u3x2 h.g36.c3162 (neg2 b586) (neg2 b365)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b212 : v 212 := u4x3 (d18868 v h) b213 b7 b214
  have b247 : v 247 := u5x2 (d18775 v h) b249 b9 b248 b81
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b558 : v 558 := u5x2 (d10479 v h) (neg2 b275) b33 b556 (neg2 b88)
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  exact u2x2 h.g33.c2858 (neg2 b558) b353

theorem d22191 (v : Nat → Prop) (h : Inputs v) : ¬ v 558 ∨ v 248 ∨ ¬ v 614 ∨ v 81 ∨ ¬ v 35 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b558 : v 558 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b353 : v 353 := u2x1 h.g33.c2858 (neg2 b558)
  have b40 : v 40 := u3x2 h.g33.c2865 (neg2 b558) (neg2 b365)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  exact u5x5 (d18775 v h) b249 b9 b247 b248 b81

theorem d22193 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 69 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr z))
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b70 : v 70 := u4x3 (d10549 v h) (neg2 b63) b68 b69
  exact u2x2 (d9095 v h) (neg2 b70) b18

theorem d22194 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b323 : ¬ v 323 := u4x0 (d22178 v h) (neg2 b379) (neg2 b445) b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b35 : v 35 := u4x0 (d22185 v h) (neg2 b379) (neg2 b445) b444
  have b20 : v 20 := u4x0 (d22187 v h) (neg2 b379) (neg2 b445) b444
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b19 : ¬ v 19 := u3x2 (d18713 v h) (neg2 b35) (neg2 b20)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b347 : ¬ v 347 := u6x0 (d22188 v h) b33 b19 (neg2 b20) (neg2 b275) (neg2 b287)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b614 : v 614 := u9x0 (d22189 v h) (neg2 b508) (neg2 b20) (neg2 b35) (neg2 b45) (neg2 b374) b394 (neg2 b445) b60
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u4x3 (d11740 v h) b33 b347 b509
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b586 : ¬ v 586 := u8x0 (d22190 v h) b556 (neg2 b614) b81 b33 (neg2 b35) (neg2 b5) (neg2 b275)
  have b95 : ¬ v 95 := u5x3 (d10484 v h) (neg2 b275) b33 b586 b584
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b558 : ¬ v 558 := u6x0 (d22191 v h) b248 (neg2 b614) b81 (neg2 b35) (neg2 b5)
  have b88 : ¬ v 88 := u5x4 (d10479 v h) (neg2 b275) b33 b558 b556
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b249 : v 249 := u5x0 (d18775 v h) b9 b247 b248 b81
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b40 : ¬ v 40 := u4x3 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b21 : ¬ v 21 := u10x5 (d14595 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b37 b7 b59 b33 (neg2 b20)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b18 : ¬ v 18 := u6x5 (d21309 v h) b88 b95 b81 b21 b60
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b281 : ¬ v 281 := u3x1 h.g26.c2310 (neg2 b445) b18
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b16 : v 16 := u5x3 (d9924 v h) b60 (neg2 b382) b442 b441
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b8 : ¬ v 8 := u4x0 h.g2.c190 (neg2 b16) (neg2 b20) (neg2 b24)
  exact u8x8 (d17316 v h) b3 (neg2 b374) (neg2 b58) b18 b8 (neg2 b20) (neg2 b378) b444

theorem d22195 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr z))
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b323 : ¬ v 323 := u4x0 (d22178 v h) (neg2 b379) (neg2 b445) b444
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b5 : v 5 := u3x2 h.g23.c2058 (neg2 b374) (neg2 b287)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b17 : v 17 := u3x2 h.g26.c2309 (neg2 b445) (neg2 b275)
  have b69 : ¬ v 69 := u2x1 (d19300 v h) (neg2 b17)
  have b35 : v 35 := u4x0 (d22185 v h) (neg2 b379) (neg2 b445) b444
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b58 : v 58 := u3x0 (d22193 v h) b69 b60
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b37 : v 37 := u4x0 (d22194 v h) (neg2 b379) (neg2 b445) b444
  exact u3x3 (d18688 v h) (neg2 b44) (neg2 b37) (neg2 b45)

theorem d22197 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 184 ∨ v 7 ∨ ¬ v 35 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b379 : ¬ v 379 := u3x0 (d22195 v h) (neg2 b445) b444
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b327 : ¬ v 327 := u2x0 (d21849 v h) b68
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b6 : ¬ v 6 := u3x2 (d18657 v h) (neg2 b35) (neg2 b8)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b21 : ¬ v 21 := u4x1 (d19384 v h) b33 b18 (neg2 b69)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b508 : v 508 := u7x5 (d21232 v h) (neg2 b69) (neg2 b63) b21 b507 b444 (neg2 b173)
  have b323 : ¬ v 323 := u6x0 (d19117 v h) b325 (neg2 b69) b327 (neg2 b137) b328
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b378 : ¬ v 378 := u5x1 (d9718 v h) b59 b393 b394 b7
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  have b25 : v 25 := u14x11 (d14717 v h) b39 (neg2 b14) b444 b378 b18 b33 (neg2 b29) (neg2 b101) b243 b194 b189 b6 (neg2 b69)
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  exact u5x5 (d19580 v h) b4 b33 b10 b18 (neg2 b69)

theorem d22198 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 576 ∨ ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b575 : ¬ v 575 := u1x0 (d21682 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b379 : ¬ v 379 := u3x0 (d22195 v h) (neg2 b445) b444
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b380 : ¬ v 380 := u8x2 (d21169 v h) b19 b576 b11 b17 b444 b373 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b13 : v 13 := u5x2 (d18925 v h) (neg2 b359) b364 b361 (neg2 b84)
  have b14 : v 14 := u5x2 (d18926 v h) (neg2 b359) b364 b361 (neg2 b85)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b27 : ¬ v 27 := u4x0 h.g5.c436 (neg2 b30) (neg2 b35) (neg2 b38)
  have b292 : v 292 := u6x3 (d18912 v h) (neg2 b287) b291 b6 b289 (neg2 b85)
  exact u3x3 h.g16.c1420 (neg2 b292) (neg2 b101) b27

theorem d22199 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 39 ∨ v 544 ∨ v 184 ∨ v 576 ∨ ¬ v 5 ∨ ¬ v 35 ∨ v 379 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : ¬ v 443 := u1x0 (d21614 v h) 
  have b9 : ¬ v 9 := u1x0 (d20817 v h) 
  have b63 : v 63 := u1x0 (d22070 v h) 
  have b507 : ¬ v 507 := u1x0 (d21781 v h) 
  have b373 : ¬ v 373 := u1x0 (d22075 v h) 
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b17 : ¬ v 17 := u2x0 (d19300 v h) (neg2 b69)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 (d18797 v h) b208 b207
  have b98 : ¬ v 98 := u3x0 (d18846 v h) b9 b243
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x2 (d21534 v h) b136 b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b21 : ¬ v 21 := u4x1 (d19384 v h) b33 b18 (neg2 b69)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b508 : v 508 := u7x5 (d21232 v h) (neg2 b69) (neg2 b63) b21 b507 b444 (neg2 b173)
  have b19 : ¬ v 19 := u4x0 h.g4.c352 (neg2 b22) (neg2 b35) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b380 : ¬ v 380 := u8x2 (d21169 v h) b19 b576 b11 b17 b444 b373 (neg2 b93)
  have b27 : v 27 := u13x0 (d21162 v h) b544 b79 (neg2 b85) b187 b182 b136 b6 b189 b184 b444 b608 b60
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  exact u4x4 (d19861 v h) (neg2 b64) (neg2 b35) (neg2 b508) (neg2 b27)

theorem d22200 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : v 29 := u1x0 (d22071 v h) 
  have b7 : ¬ v 7 := u3x2 (d18652 v h) (neg2 b35) (neg2 b5)
  have b60 : ¬ v 60 := u2x0 (d22140 v h) b444
  have b379 : ¬ v 379 := u3x0 (d22195 v h) (neg2 b445) b444
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b18 : ¬ v 18 := u3x2 (d21272 v h) b58 b60
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18909 v h) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b69 : v 69 := u3x1 (d22193 v h) b58 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b3 : v 3 := u3x1 (d20469 v h) b68 b18
  have b173 : v 173 := u2x0 (d21147 v h) b68
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b100 : ¬ v 100 := u3x0 (d21548 v h) b20 (neg2 b69)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b8 : ¬ v 8 := u6x0 (d22197 v h) b184 b7 (neg2 b35) (neg2 b445) b444
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b39 : v 39 := u6x0 (d22198 v h) b576 (neg2 b5) (neg2 b35) (neg2 b445) b444
  have b6 : v 6 := u9x0 (d22199 v h) (neg2 b39) b544 b184 b576 (neg2 b5) (neg2 b35) b379 b444
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b94 : v 94 := u7x4 (d19850 v h) (neg2 b5) b217 b8 b7 b212 (neg2 b6)
  have b10 : v 10 := u5x2 (d19580 v h) b4 b33 b18 (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

end Cached8101.AsymSevenEight
