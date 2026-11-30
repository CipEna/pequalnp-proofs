import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup18

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11752 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 349 ∨ ¬ v 102 ∨ v 319 ∨ ¬ v 518 ∨ v 63 ∨ v 21 ∨ ¬ v 347 ∨ v 612 ∨ v 35 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b518 : v 518 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b24 : v 24 := u16x3 (d9016 v h) (neg2 b518) b37 b35 (neg2 b2) (neg2 b18) b63 b521 b21 (neg2 b17) b247 (neg2 b5) (neg2 b6) (neg2 b86) b252 (neg2 b3)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b56 : ¬ v 56 := u4x3 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b50)
  have b351 : v 351 := u6x4 (d10091 v h) b90 b352 (neg2 b347) b349 b348
  have b321 : v 321 := u5x4 (d10056 v h) b89 (neg2 b317) b318 b319
  have b97 : ¬ v 97 := u3x1 h.g18.c1642 (neg2 b321) b56
  exact u2x2 h.g21.c1871 (neg2 b351) b97

theorem d11753 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 544 ∨ v 546 ∨ v 547 ∨ v 543 ∨ v 550 ∨ v 548 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d11754 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 550 ∨ ¬ v 347 ∨ ¬ v 444 ∨ ¬ v 33 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b21 : ¬ v 21 := u12x0 (d11751 v h) (neg2 b376) (neg2 b347) b584 b612 b413 b414 b374 b375 (neg2 b33) b173 (neg2 b59)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b377 : ¬ v 377 := u5x1 (d9981 v h) (neg2 b61) b35 b522 b521
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b102 : v 102 := u13x0 (d9005 v h) b81 b21 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b37 : v 37 := u12x0 (d11752 v h) b349 (neg2 b102) b319 (neg2 b518) b63 b21 (neg2 b347) b612 b35 b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b317 : ¬ v 317 := u11x0 (d11753 v h) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b23 : v 23 := u6x0 (d10144 v h) (neg2 b311) (neg2 b86) b548 b547 b550
  have b14 : v 14 := u6x0 (d10137 v h) (neg2 b311) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d11755 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 21 ∨ ¬ v 444 ∨ ¬ v 33 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b507 : ¬ v 507 := u5x0 (d11747 v h) (neg2 b444) (neg2 b33) b173 (neg2 b59)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b550 : ¬ v 550 := u6x0 (d11749 v h) (neg2 b444) (neg2 b33) b508 b173 (neg2 b59)
  have b376 : ¬ v 376 := u7x0 (d11754 v h) b550 (neg2 b347) (neg2 b444) (neg2 b33) b173 (neg2 b59)
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b24 : ¬ v 24 := u4x1 h.g4.c343 (neg2 b17) (neg2 b33) (neg2 b40)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d11756 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 444 ∨ ¬ v 33 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b507 : ¬ v 507 := u5x0 (d11747 v h) (neg2 b444) (neg2 b33) b173 (neg2 b59)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b550 : ¬ v 550 := u6x0 (d11749 v h) (neg2 b444) (neg2 b33) b508 b173 (neg2 b59)
  have b376 : ¬ v 376 := u7x0 (d11754 v h) b550 (neg2 b347) (neg2 b444) (neg2 b33) b173 (neg2 b59)
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b102 : v 102 := u13x0 (d9005 v h) b81 b21 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b614 : ¬ v 614 := u7x0 (d11755 v h) b21 (neg2 b444) (neg2 b33) b508 b173 (neg2 b59)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b321 : v 321 := u5x4 (d10056 v h) b89 (neg2 b317) b318 b319
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b95 : ¬ v 95 := u3x1 h.g18.c1641 (neg2 b321) b40
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d11757 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 33 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b507 : ¬ v 507 := u5x0 (d11747 v h) (neg2 b444) (neg2 b33) b173 (neg2 b59)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b550 : ¬ v 550 := u6x0 (d11749 v h) (neg2 b444) (neg2 b33) b508 b173 (neg2 b59)
  have b376 : ¬ v 376 := u7x0 (d11754 v h) b550 (neg2 b347) (neg2 b444) (neg2 b33) b173 (neg2 b59)
  have b21 : v 21 := u6x0 (d11756 v h) (neg2 b444) (neg2 b33) b508 b173 (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  exact u6x6 (d11748 v h) b376 b37 (neg2 b21) (neg2 b347) b173 (neg2 b59)

theorem d11758 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 466 ∨ ¬ v 21 ∨ ¬ v 347 ∨ v 444 ∨ ¬ v 33 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b465 : ¬ v 465 := u2x0 h.g27.c2373 (neg2 b305)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b79 : ¬ v 79 := u9x0 (d10521 v h) b336 (neg2 b86) b19 b340 b292 b288 b291 b339
  have b349 : v 349 := u6x3 (d10091 v h) b90 b352 (neg2 b347) b351 b348
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b443 : ¬ v 443 := u2x0 h.g26.c2291 (neg2 b83)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b61 : v 61 := u5x0 (d9940 v h) (neg2 b380) b22 b466 b465
  exact u9x9 (d5918 v h) (neg2 b61) b444 (neg2 b86) b339 b291 b292 b340 b443 b19

theorem d11759 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 347 ∨ ¬ v 33 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : ¬ v 444 := u5x0 (d11757 v h) (neg2 b33) b508 b173 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b376 : v 376 := u6x0 (d11748 v h) b37 (neg2 b21) (neg2 b347) b173 (neg2 b59)
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b81 : v 81 := u8x0 (d11758 v h) b466 (neg2 b21) (neg2 b347) b444 (neg2 b33) b173 (neg2 b59)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b413 : v 413 := u12x5 (d11751 v h) (neg2 b21) (neg2 b376) (neg2 b347) b584 b612 b414 b374 b375 (neg2 b33) b173 (neg2 b59)
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  exact u4x4 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d11760 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 614 ∨ v 586 ∨ ¬ v 287 ∨ v 35 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b583 : ¬ v 583 := u2x0 h.g35.c3128 (neg2 b81)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b102 : ¬ v 102 := u5x4 (d10273 v h) b35 (neg2 b287) b614 b612
  have b95 : ¬ v 95 := u6x3 (d10217 v h) b35 (neg2 b287) b586 b584 b583
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d11761 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 81 ∨ v 21 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d11762 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 287 ∨ v 21 ∨ ¬ v 347 ∨ ¬ v 33 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b81 : ¬ v 81 := u6x0 (d11760 v h) b614 b586 (neg2 b287) b35 (neg2 b75)
  have b102 : v 102 := u5x0 (d11761 v h) b81 b21 b173 (neg2 b59)
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  have b61 : ¬ v 61 := u5x1 (d11437 v h) b35 (neg2 b102) b614 (neg2 b287)
  have b63 : ¬ v 63 := u6x1 (d10749 v h) b37 (neg2 b102) b35 (neg2 b347) (neg2 b287)
  have b60 : ¬ v 60 := u3x1 h.g39.c3438 (neg2 b612) b34
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  exact u2x2 h.g30.c2596 (neg2 b518) b50

theorem d11763 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 287 ∨ v 550 ∨ v 21 ∨ v 35 ∨ v 34 ∨ v 521 ∨ v 517 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 86 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : ¬ v 60 := u3x1 h.g39.c3438 (neg2 b612) b34
  have b61 : ¬ v 61 := u3x1 h.g39.c3439 (neg2 b612) b35
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d11764 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 81 ∨ v 10 ∨ v 21 ∨ ¬ v 33 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b24 : ¬ v 24 := u4x1 h.g4.c343 (neg2 b17) (neg2 b33) (neg2 b40)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d11765 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 347 ∨ ¬ v 33 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b21 : ¬ v 21 := u6x0 (d11759 v h) (neg2 b347) (neg2 b33) b508 b173 (neg2 b59)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b444 : ¬ v 444 := u5x0 (d11757 v h) (neg2 b33) b508 b173 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b612 : ¬ v 612 := u12x0 (d11763 v h) (neg2 b287) b550 b21 b35 b34 b521 b517 (neg2 b5) (neg2 b2) (neg2 b86) b19
  have b37 : v 37 := u7x0 (d11762 v h) (neg2 b287) b21 (neg2 b347) (neg2 b33) b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b102 : v 102 := u5x0 (d11761 v h) b81 b21 b173 (neg2 b59)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b40 : ¬ v 40 := u7x0 (d11764 v h) b81 b10 b21 (neg2 b33) b173 (neg2 b59)
  have b377 : ¬ v 377 := u8x6 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 b444
  have b507 : v 507 := u5x4 (d10123 v h) b40 (neg2 b365) b509 b508
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d11766 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 33 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : ¬ v 444 := u5x0 (d11757 v h) (neg2 b33) b508 b173 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b21 : ¬ v 21 := u6x0 (d11759 v h) (neg2 b347) (neg2 b33) b508 b173 (neg2 b59)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b81 : v 81 := u6x0 (d11765 v h) (neg2 b347) (neg2 b33) b508 b173 (neg2 b59)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b547 : ¬ v 547 := u2x0 h.g31.c2749 (neg2 b81)
  have b548 : v 548 := u6x3 (d10148 v h) b19 (neg2 b287) (neg2 b86) b547 b550
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d11767 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 102 ∨ v 547 ∨ v 612 ∨ v 548 ∨ v 443 ∨ v 355 ∨ v 78 ∨ v 444 ∨ ¬ v 33 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b550 : v 550 := u6x5 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b335 : ¬ v 335 := u3x1 h.g32.c2779 (neg2 b550) b19
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b22 : ¬ v 22 := u8x0 (d11710 v h) b355 (neg2 b33) (neg2 b102) b78 (neg2 b353) b173 (neg2 b59)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b24 : v 24 := u3x2 h.g32.c2783 (neg2 b550) (neg2 b365)
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b542 : v 542 := u5x1 (d10127 v h) b305 b540 b539 (neg2 b84)
  exact u3x3 h.g31.c2701 (neg2 b542) (neg2 b365) b15

theorem d11768 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 612 ∨ v 548 ∨ v 443 ∨ v 355 ∨ v 81 ∨ ¬ v 379 ∨ v 78 ∨ v 444 ∨ ¬ v 33 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b102 : v 102 := u5x0 (d11761 v h) b81 b21 b173 (neg2 b59)
  have b287 : ¬ v 287 := u12x0 (d11767 v h) (neg2 b102) b547 b612 b548 b443 b355 b78 b444 (neg2 b33) b173 (neg2 b59)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b38 : v 38 := u5x0 (d10272 v h) (neg2 b305) b614 b612 (neg2 b102)
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  exact u2x2 h.g31.c2694 (neg2 b542) b353

theorem d11769 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b444 : ¬ v 444 := u5x0 (d11757 v h) (neg2 b33) b508 b173 (neg2 b59)
  have b347 : ¬ v 347 := u5x0 (d11766 v h) (neg2 b33) b508 b173 (neg2 b59)
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b377 : ¬ v 377 := u3x1 h.g29.c2546 (neg2 b507) b35
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b21 : v 21 := u12x0 (d11768 v h) b612 b548 b443 b355 b81 (neg2 b379) b78 b444 (neg2 b33) b173 (neg2 b59)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d11770 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 591 ∨ v 367 ∨ v 592 ∨ v 81 ∨ ¬ v 21 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b273 : ¬ v 273 := u2x0 h.g14.c1273 (neg2 b97)
  have b54 : v 54 := u5x0 (d10233 v h) (neg2 b305) (neg2 b97) b592 b591
  have b274 : v 274 := u6x5 (d9900 v h) b81 (neg2 b77) b273 b272 b53
  have b56 : ¬ v 56 := u4x3 h.g6.c559 (neg2 b38) (neg2 b40) (neg2 b54)
  exact u2x2 h.g14.c1277 (neg2 b274) b56

theorem d11771 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 35 ∨ v 81 ∨ ¬ v 21 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b379 : v 379 := u5x1 (d9983 v h) (neg2 b61) b35 b522 b521
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b444 : v 444 := u9x1 (d5918 v h) (neg2 b61) (neg2 b86) b339 b291 b292 b340 b443 b19
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b591 : ¬ v 591 := u3x0 h.g36.c3218 (neg2 b379) b53
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b365 : ¬ v 365 := u9x0 (d11770 v h) b591 b367 b592 b81 (neg2 b21) b508 b173 (neg2 b59)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11772 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ ¬ v 21 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b377 : v 377 := u7x0 (d11771 v h) b35 b81 (neg2 b21) b508 b173 (neg2 b59)
  have b61 : ¬ v 61 := u5x0 (d9981 v h) (neg2 b377) b35 b522 b521
  have b63 : v 63 := u5x0 (d9980 v h) (neg2 b377) b35 b522 b521
  have b591 : ¬ v 591 := u3x0 h.g36.c3216 (neg2 b377) b51
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b379 : ¬ v 379 := u5x1 (d9721 v h) (neg2 b63) b9 b397 b398
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b443 : v 443 := u12x9 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b336 b288
  have b365 : ¬ v 365 := u9x0 (d11770 v h) b591 b367 b592 b81 (neg2 b21) b508 b173 (neg2 b59)
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b380 : ¬ v 380 := u10x1 (d11729 v h) (neg2 b63) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11773 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 591 ∨ v 81 ∨ ¬ v 21 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b35 : v 35 := u6x0 (d11772 v h) b81 (neg2 b21) b508 b173 (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b413 : ¬ v 413 := u3x0 h.g24.c2187 (neg2 b305) b12
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b380 : ¬ v 380 := u10x1 (d11729 v h) (neg2 b63) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b365 : ¬ v 365 := u9x0 (d11770 v h) b591 b367 b592 b81 (neg2 b21) b508 b173 (neg2 b59)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11774 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 81 ∨ ¬ v 21 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b35 : v 35 := u6x0 (d11772 v h) b81 (neg2 b21) b508 b173 (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b413 : ¬ v 413 := u3x0 h.g24.c2187 (neg2 b305) b12
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b591 : ¬ v 591 := u3x0 h.g36.c3216 (neg2 b377) b51
  have b379 : v 379 := u7x0 (d11773 v h) b591 b81 (neg2 b21) b508 b173 (neg2 b59)
  have b373 : v 373 := u10x4 (d11597 v h) b542 b508 (neg2 b379) b33 b540 b9 b1 (neg2 b84) b539
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b63 : ¬ v 63 := u5x0 (d9721 v h) (neg2 b379) b9 b397 b398
  have b443 : ¬ v 443 := u4x3 h.g40.c3599 (neg2 b69) (neg2 b172) (neg2 b373)
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b376 : ¬ v 376 := u5x1 (d9976 v h) b63 b34 b517 b518
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b37 : v 37 := u6x1 (d11748 v h) b376 (neg2 b21) (neg2 b347) b173 (neg2 b59)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b22 : ¬ v 22 := u4x1 h.g4.c359 (neg2 b21) (neg2 b37) (neg2 b38)
  have b365 : ¬ v 365 := u9x0 (d11770 v h) b591 b367 b592 b81 (neg2 b21) b508 b173 (neg2 b59)
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  exact u11x11 (d11753 v h) (neg2 b317) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)

theorem d11775 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 81 ∨ ¬ v 21 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b35 : v 35 := u6x0 (d11772 v h) b81 (neg2 b21) b508 b173 (neg2 b59)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b61 : v 61 := u6x0 (d11774 v h) b81 (neg2 b21) b508 b173 (neg2 b59)
  have b82 : ¬ v 82 := u13x2 (d11684 v h) (neg2 b347) b9 (neg2 b5) b540 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b84) (neg2 b18) b1 (neg2 b17) (neg2 b61)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b281 : ¬ v 281 := u6x1 (d10014 v h) b89 b286 b283 b282 b285
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b591 : ¬ v 591 := u3x0 h.g36.c3218 (neg2 b379) b53
  have b63 : ¬ v 63 := u5x0 (d9721 v h) (neg2 b379) b9 b397 b398
  have b60 : v 60 := u5x0 (d9912 v h) (neg2 b379) b10 b430 b429
  have b376 : ¬ v 376 := u5x1 (d9976 v h) b63 b34 b517 b518
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b365 : ¬ v 365 := u9x0 (d11770 v h) b591 b367 b592 b81 (neg2 b21) b508 b173 (neg2 b59)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11776 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 21 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b35 : v 35 := u6x0 (d11772 v h) b81 (neg2 b21) b508 b173 (neg2 b59)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b61 : v 61 := u6x0 (d11774 v h) b81 (neg2 b21) b508 b173 (neg2 b59)
  have b82 : ¬ v 82 := u13x2 (d11684 v h) (neg2 b347) b9 (neg2 b5) b540 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b84) (neg2 b18) b1 (neg2 b17) (neg2 b61)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b281 : ¬ v 281 := u6x1 (d10014 v h) b89 b286 b283 b282 b285
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b379 : ¬ v 379 := u6x0 (d11775 v h) b81 (neg2 b21) b508 b173 (neg2 b59)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b591 : v 591 := u7x1 (d11773 v h) b379 b81 (neg2 b21) b508 b173 (neg2 b59)
  have b376 : v 376 := u5x1 (d9915 v h) (neg2 b63) b10 b430 b429
  exact u3x3 h.g36.c3215 (neg2 b591) (neg2 b376) b50

theorem d11777 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b81 : v 81 := u5x0 (d11776 v h) (neg2 b21) b508 b173 (neg2 b59)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b63 : ¬ v 63 := u5x0 (d9721 v h) (neg2 b379) b9 b397 b398
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d11778 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 81 ∨ v 522 ∨ v 518 ∨ v 521 ∨ v 517 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d11779 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 578 ∨ v 550 ∨ v 21 ∨ v 522 ∨ v 518 ∨ v 462 ∨ v 521 ∨ v 517 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 19 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b575 : ¬ v 575 := u2x0 h.g34.c3046 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b547 : ¬ v 547 := u2x0 h.g31.c2749 (neg2 b81)
  have b63 : v 63 := u8x0 (d11778 v h) (neg2 b81) b522 b518 b521 b517 (neg2 b5) (neg2 b2)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b461 : v 461 := u5x3 (d9937 v h) (neg2 b63) (neg2 b379) b21 b462
  have b287 : ¬ v 287 := u9x0 (d10629 v h) b576 b575 b550 b578 b19 (neg2 b75) b548 b547
  exact u2x2 h.g27.c2361 (neg2 b461) b287

theorem d11780 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 443 ∨ v 21 ∨ v 518 ∨ v 51 ∨ ¬ v 347 ∨ v 521 ∨ v 517 ∨ ¬ v 5 ∨ v 90 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 86 ∨ v 19 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b547 : v 547 := u6x4 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b550
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b379 : ¬ v 379 := u3x1 h.g32.c2756 (neg2 b547) b21
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b35 : v 35 := u5x2 (d9983 v h) (neg2 b61) b379 b522 b521
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b60 : ¬ v 60 := u5x0 (d9979 v h) b379 b34 b517 b518
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b97 : ¬ v 97 := u9x3 (d11446 v h) b51 (neg2 b61) (neg2 b2) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  have b104 : ¬ v 104 := u5x2 (d8959 v h) b51 b619 (neg2 b61) (neg2 b287)
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d11781 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 374 ∨ ¬ v 379 ∨ v 375 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b10 : v 10 := u3x2 h.g24.c2169 (neg2 b411) (neg2 b379)
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d11782 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 34 ∨ v 543 ∨ v 544 ∨ v 548 ∨ v 547 ∨ ¬ v 102 ∨ v 550 ∨ ¬ v 347 ∨ v 612 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b317 : ¬ v 317 := u11x0 (d11753 v h) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11783 (v : Nat → Prop) (h : Inputs v) : v 546 ∨ v 367 ∨ v 591 ∨ v 543 ∨ v 544 ∨ v 592 ∨ v 548 ∨ v 547 ∨ ¬ v 102 ∨ v 550 ∨ v 612 ∨ v 90 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 86 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : ¬ v 546 := fun z => rejected (Or.inl z)
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b317 : ¬ v 317 := u11x0 (d11753 v h) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b23 : v 23 := u6x0 (d10144 v h) (neg2 b311) (neg2 b86) b548 b547 b550
  have b14 : v 14 := u6x0 (d10137 v h) (neg2 b311) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d11784 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 546 ∨ ¬ v 347 ∨ v 507 ∨ v 508 ∨ v 509 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  exact u4x4 h.g3.c249 (neg2 b10) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d11785 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 544 ∨ v 592 ∨ ¬ v 61 ∨ v 548 ∨ v 547 ∨ v 63 ∨ ¬ v 102 ∨ v 550 ∨ v 522 ∨ v 50 ∨ ¬ v 347 ∨ v 612 ∨ v 507 ∨ v 508 ∨ v 521 ∨ v 517 ∨ v 509 ∨ ¬ v 5 ∨ v 90 ∨ v 540 ∨ v 539 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 84 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 86 ∨ v 366 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b591 : ¬ v 591 := u3x0 h.g36.c3215 (neg2 b376) b50
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b377 : ¬ v 377 := u5x1 (d9981 v h) (neg2 b61) b35 b522 b521
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b9 : ¬ v 9 := u17x0 (d11782 v h) (neg2 b34) b543 b544 b548 b547 (neg2 b102) b550 (neg2 b347) b612 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b85) (neg2 b2) (neg2 b17) (neg2 b86)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b546 : v 546 := u17x0 (d11783 v h) b367 b591 b543 b544 b592 b548 b547 (neg2 b102) b550 b612 b90 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86) b366
  have b614 : ¬ v 614 := u6x0 (d11784 v h) (neg2 b546) (neg2 b347) b507 b508 b509
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d11786 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 411 ∨ v 413 ∨ v 414 ∨ v 548 ∨ v 547 ∨ v 550 ∨ ¬ v 347 ∨ ¬ v 5 ∨ v 540 ∨ v 539 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 84 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b542 : v 542 := u6x2 (d10134 v h) b15 (neg2 b317) b540 b539 (neg2 b84)
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b543 : ¬ v 543 := u3x0 h.g31.c2717 (neg2 b382) b16
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  exact u11x11 (d11753 v h) (neg2 b317) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)

theorem d11787 (v : Nat → Prop) (h : Inputs v) : v 543 ∨ v 548 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b543 : ¬ v 543 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : ¬ v 21 := u4x0 (d11777 v h) b508 b173 (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b63 : ¬ v 63 := u16x0 (d11780 v h) b443 b21 b518 b51 (neg2 b347) b521 b517 (neg2 b5) b90 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b86) b19 b348
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b287 : ¬ v 287 := u6x1 (d10148 v h) b19 (neg2 b86) b548 b547 b550
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b61 : v 61 := u5x0 (d9936 v h) (neg2 b379) b21 b461 b462
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b603 : ¬ v 603 := u3x0 h.g38.c3350 (neg2 b379) b21
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b606 : ¬ v 606 := u3x0 h.g38.c3375 (neg2 b347) b21
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b444 : v 444 := u5x4 (d10345 v h) b21 (neg2 b347) b445 b443
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b411 : ¬ v 411 := u8x0 (d11781 v h) b374 (neg2 b379) b375 (neg2 b5) (neg2 b6) (neg2 b137) (neg2 b69)
  have b317 : ¬ v 317 := u19x0 (d11786 v h) b411 b413 b414 b548 b547 b550 (neg2 b347) (neg2 b5) b540 b539 (neg2 b3) (neg2 b6) (neg2 b85) (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b17) (neg2 b86)
  have b100 : ¬ v 100 := u5x1 (d10255 v h) b317 b604 b603 b606
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b81 : ¬ v 81 := u13x0 (d11779 v h) b578 b550 b21 b522 b518 b462 b521 b517 (neg2 b5) (neg2 b2) b19 (neg2 b75)
  have b102 : v 102 := u5x0 (d11761 v h) b81 b21 b173 (neg2 b59)
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b376 : ¬ v 376 := u31x0 (d11785 v h) b544 b592 (neg2 b61) b548 b547 b63 (neg2 b102) b550 b522 b50 (neg2 b347) b612 b507 b508 b521 b517 b509 (neg2 b5) b90 b540 b539 (neg2 b3) (neg2 b6) (neg2 b85) (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b17) (neg2 b86) b366
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b203 : ¬ v 203 := u2x0 h.g11.c997 (neg2 b97)
  have b202 : v 202 := u6x4 (d9852 v h) b79 (neg2 b77) b203 b204 b51
  have b54 : v 54 := u2x1 h.g11.c995 (neg2 b202)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b49) (neg2 b54)
  have b93 : ¬ v 93 := u6x5 (d10202 v h) b22 (neg2 b305) b576 b578 b575
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b546 : ¬ v 546 := u6x1 (d11784 v h) (neg2 b614) (neg2 b347) b507 b508 b509
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b591 : v 591 := u17x2 (d11783 v h) b546 b367 b543 b544 b592 b548 b547 (neg2 b102) b550 b612 b90 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86) b366
  have b53 : v 53 := u3x2 h.g36.c3218 (neg2 b591) (neg2 b379)
  have b56 : ¬ v 56 := u4x3 h.g6.c557 (neg2 b37) (neg2 b40) (neg2 b53)
  have b38 : ¬ v 38 := u4x1 h.g6.c555 (neg2 b37) (neg2 b53) (neg2 b54)
  have b382 : ¬ v 382 := u3x1 h.g36.c3220 (neg2 b591) b56
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b16 : v 16 := u7x3 (d11607 v h) (neg2 b365) (neg2 b66) b411 b543 b4 (neg2 b85)
  exact u4x4 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35) (neg2 b40)

theorem d11788 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b21 : ¬ v 21 := u4x0 (d11777 v h) b508 b173 (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b63 : ¬ v 63 := u16x0 (d11780 v h) b443 b21 b518 b51 (neg2 b347) b521 b517 (neg2 b5) b90 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b86) b19 b348
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b81 : ¬ v 81 := u13x0 (d11779 v h) b578 b550 b21 b522 b518 b462 b521 b517 (neg2 b5) (neg2 b2) b19 (neg2 b75)
  have b102 : v 102 := u5x0 (d11761 v h) b81 b21 b173 (neg2 b59)
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b287 : ¬ v 287 := u6x1 (d10148 v h) b19 (neg2 b86) b548 b547 b550
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b444 : v 444 := u5x4 (d10345 v h) b21 (neg2 b347) b445 b443
  have b61 : v 61 := u5x0 (d9936 v h) (neg2 b379) b21 b461 b462
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b411 : ¬ v 411 := u8x0 (d11781 v h) b374 (neg2 b379) b375 (neg2 b5) (neg2 b6) (neg2 b137) (neg2 b69)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b376 : ¬ v 376 := u31x0 (d11785 v h) b544 b592 (neg2 b61) b548 b547 b63 (neg2 b102) b550 b522 b50 (neg2 b347) b612 b507 b508 b521 b517 b509 (neg2 b5) b90 b540 b539 (neg2 b3) (neg2 b6) (neg2 b85) (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b17) (neg2 b86) b366
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b317 : ¬ v 317 := u19x0 (d11786 v h) b411 b413 b414 b548 b547 b550 (neg2 b347) (neg2 b5) b540 b539 (neg2 b3) (neg2 b6) (neg2 b85) (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b17) (neg2 b86)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b273 : ¬ v 273 := u2x0 h.g14.c1273 (neg2 b97)
  have b543 : v 543 := u5x0 (d11787 v h) b548 b508 b173 (neg2 b59)
  have b10 : v 10 := u3x2 h.g31.c2715 (neg2 b543) (neg2 b379)
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b259 : v 259 := u10x5 (d9018 v h) b376 (neg2 b49) (neg2 b347) b33 (neg2 b18) (neg2 b10) (neg2 b17) (neg2 b172) (neg2 b3)
  have b274 : v 274 := u6x5 (d9900 v h) b81 (neg2 b77) b273 b272 b53
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b56 : v 56 := u2x1 h.g14.c1277 (neg2 b274)
  exact u4x4 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b49) (neg2 b56)

theorem d11789 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 (d11769 v h) b508 b173 (neg2 b59)
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b21 : ¬ v 21 := u4x0 (d11777 v h) b508 b173 (neg2 b59)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b63 : ¬ v 63 := u16x0 (d11780 v h) b443 b21 b518 b51 (neg2 b347) b521 b517 (neg2 b5) b90 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b86) b19 b348
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b548 : v 548 := u4x0 (d11788 v h) b508 b173 (neg2 b59)
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b619 : ¬ v 619 := u3x0 h.g39.c3513 (neg2 b377) b51
  have b591 : ¬ v 591 := u3x0 h.g36.c3216 (neg2 b377) b51
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b376 : ¬ v 376 := u5x1 (d9976 v h) b63 b34 b517 b518
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b620 : ¬ v 620 := u3x0 h.g39.c3521 (neg2 b60) b50
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b104 : ¬ v 104 := u5x2 (d10294 v h) b51 (neg2 b287) b620 b619
  have b97 : ¬ v 97 := u5x2 (d10236 v h) b51 (neg2 b287) b592 b591
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d11790 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 612 ∨ v 544 ∨ v 12 ∨ ¬ v 102 ∨ v 543 ∨ v 34 ∨ ¬ v 5 ∨ v 4 ∨ v 540 ∨ v 539 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b305 : ¬ v 305 := u3x1 h.g24.c2187 (neg2 b413) b12
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b542 : v 542 := u5x1 (d10127 v h) b305 b540 b539 (neg2 b84)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u5x5 (d11724 v h) (neg2 b365) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)

theorem d11791 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 548 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b61 : ¬ v 61 := u5x4 (d11685 v h) (neg2 b508) (neg2 b3) (neg2 b6) (neg2 b59)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  exact u10x10 (d11750 v h) b81 b614 b586 b542 (neg2 b21) b583 b584 b612 b173 (neg2 b59)

theorem d11792 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b61 : ¬ v 61 := u5x4 (d11685 v h) (neg2 b508) (neg2 b3) (neg2 b6) (neg2 b59)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b21 : v 21 := u3x2 h.g32.c2765 (neg2 b548) (neg2 b63)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b413 : ¬ v 413 := u14x0 (d11790 v h) b612 b544 b12 (neg2 b102) b543 b34 (neg2 b5) b4 b540 b539 (neg2 b6) (neg2 b85) (neg2 b84)
  have b414 : ¬ v 414 := u4x0 (d11791 v h) (neg2 b548) b173 (neg2 b59)
  have b375 : ¬ v 375 := u5x2 (d10500 v h) b414 b413 (neg2 b137) (neg2 b69)
  have b411 : v 411 := u5x4 (d10426 v h) (neg2 b63) b10 b414 b413
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b80 : ¬ v 80 := u2x1 h.g24.c2162 (neg2 b411)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b443 : v 443 := u12x11 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337
  have b62 : ¬ v 62 := u3x1 h.g32.c2764 (neg2 b548) b20
  have b378 : ¬ v 378 := u3x1 h.g26.c2294 (neg2 b443) b20
  exact u2x2 h.g27.c2401 b378 b62

theorem d11793 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 21 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b61 : ¬ v 61 := u5x4 (d11685 v h) (neg2 b508) (neg2 b3) (neg2 b6) (neg2 b59)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b80 : ¬ v 80 := u2x1 h.g24.c2162 (neg2 b411)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b443 : v 443 := u12x11 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d11794 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b548 : ¬ v 548 := u3x0 (d11792 v h) b173 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b61 : ¬ v 61 := u5x4 (d11685 v h) (neg2 b508) (neg2 b3) (neg2 b6) (neg2 b59)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b79 : ¬ v 79 := u9x0 (d10521 v h) b336 (neg2 b86) b19 b340 b292 b288 b291 b339
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b413 : ¬ v 413 := u14x0 (d11790 v h) b612 b544 b12 (neg2 b102) b543 b34 (neg2 b5) b4 b540 b539 (neg2 b6) (neg2 b85) (neg2 b84)
  have b411 : ¬ v 411 := u4x0 (d11793 v h) (neg2 b21) b173 (neg2 b59)
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  have b317 : ¬ v 317 := u11x0 (d11753 v h) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11795 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 544 ∨ v 612 ∨ ¬ v 102 ∨ v 443 ∨ v 548 ∨ v 543 ∨ v 547 ∨ v 444 ∨ v 34 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 137 ∨ v 19 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : ¬ v 445 := u4x3 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b414)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  exact u11x11 (d11753 v h) (neg2 b317) b544 b546 b547 b543 b550 b548 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b86)

theorem d11796 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 612 ∨ v 411 ∨ ¬ v 102 ∨ v 443 ∨ v 548 ∨ v 543 ∨ v 547 ∨ v 444 ∨ v 34 ∨ ¬ v 33 ∨ ¬ v 63 ∨ v 4 ∨ v 540 ∨ v 539 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 84 ∨ ¬ v 17 ∨ ¬ v 137 ∨ v 19 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b414 : ¬ v 414 := u16x0 (d11795 v h) b544 b612 (neg2 b102) b443 b548 b543 b547 b444 b34 b4 (neg2 b3) (neg2 b17) (neg2 b137) b19 (neg2 b172)
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b12 : v 12 := u14x3 (d11790 v h) (neg2 b413) b612 b544 (neg2 b102) b543 b34 (neg2 b5) b4 b540 b539 (neg2 b6) (neg2 b85) (neg2 b84)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  exact u3x3 h.g39.c3458 (neg2 b614) (neg2 b353) b38

theorem d11797 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 373 ∨ v 612 ∨ v 291 ∨ ¬ v 102 ∨ v 443 ∨ v 548 ∨ v 547 ∨ v 444 ∨ v 35 ∨ v 34 ∨ v 540 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 1 ∨ ¬ v 86 ∨ ¬ v 137 ∨ ¬ v 69 ∨ v 19 ∨ v 288 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b375 : ¬ v 375 := u4x2 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b413)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : v 550 := u6x5 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547
  have b289 : v 289 := u7x4 (d10024 v h) b19 (neg2 b86) b292 b291 b288 (neg2 b287)
  have b24 : v 24 := u3x2 h.g32.c2783 (neg2 b550) (neg2 b365)
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b374 : v 374 := u4x1 (d10296 v h) (neg2 b82) b375 b373
  have b542 : ¬ v 542 := u3x0 h.g31.c2701 (neg2 b365) b15
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u5x5 (d8416 v h) (neg2 b275) b542 b1 b540 (neg2 b84)

theorem d11798 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ v 339 ∨ v 291 ∨ v 411 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : ¬ v 612 := fun z => rejected (Or.inl z)
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b21 : ¬ v 21 := u3x0 (d11794 v h) b173 (neg2 b59)
  have b102 : v 102 := u5x0 (d11761 v h) b81 b21 b173 (neg2 b59)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b548 : ¬ v 548 := u3x0 (d11792 v h) b173 (neg2 b59)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b61 : ¬ v 61 := u5x4 (d11685 v h) (neg2 b508) (neg2 b3) (neg2 b6) (neg2 b59)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b10 : v 10 := u22x0 (d11796 v h) b612 b411 (neg2 b102) b443 b548 b543 b547 b444 b34 (neg2 b33) (neg2 b63) b4 b540 b539 (neg2 b3) (neg2 b6) (neg2 b84) (neg2 b17) (neg2 b137) b19 (neg2 b172)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b413 : ¬ v 413 := u20x0 (d11797 v h) b373 b612 b291 (neg2 b102) b443 b548 b547 b444 b35 b34 b540 (neg2 b2) (neg2 b18) b1 (neg2 b86) (neg2 b137) (neg2 b69) b19 b288
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b445 : ¬ v 445 := u4x3 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b414)
  have b544 : v 544 := u16x1 (d11795 v h) (neg2 b414) b612 (neg2 b102) b443 b548 b543 b547 b444 b34 b4 (neg2 b3) (neg2 b17) (neg2 b137) b19 (neg2 b172)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b337 : v 337 := u7x3 (d10080 v h) b19 (neg2 b86) b340 (neg2 b335) b339 b336
  have b355 : ¬ v 355 := u2x0 h.g21.c1902 (neg2 b64)
  have b83 : v 83 := u2x1 h.g20.c1766 (neg2 b337)
  have b379 : ¬ v 379 := u12x6 (d11768 v h) b21 b612 b548 b443 b355 b81 b78 b444 (neg2 b33) b173 (neg2 b59)
  exact u2x2 h.g29.c2534 b379 (neg2 b83)

theorem d11799 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : ¬ v 21 := u3x0 (d11794 v h) b173 (neg2 b59)
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  exact u7x7 (d11764 v h) (neg2 b40) b81 b10 b21 (neg2 b33) b173 (neg2 b59)

theorem d11800 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 9 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b21 : ¬ v 21 := u3x0 (d11794 v h) b173 (neg2 b59)
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d11801 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b612 : ¬ v 612 := u3x0 (d11799 v h) b173 (neg2 b59)
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b21 : ¬ v 21 := u3x0 (d11794 v h) b173 (neg2 b59)
  have b102 : v 102 := u5x0 (d11761 v h) b81 b21 b173 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b548 : ¬ v 548 := u3x0 (d11792 v h) b173 (neg2 b59)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b61 : ¬ v 61 := u5x4 (d11685 v h) (neg2 b508) (neg2 b3) (neg2 b6) (neg2 b59)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b10 : v 10 := u22x0 (d11796 v h) b612 b411 (neg2 b102) b443 b548 b543 b547 b444 b34 (neg2 b33) (neg2 b63) b4 b540 b539 (neg2 b3) (neg2 b6) (neg2 b84) (neg2 b17) (neg2 b137) b19 (neg2 b172)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b95 : v 95 := u4x0 (d11800 v h) b9 b173 (neg2 b59)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  exact u6x6 (d11798 v h) b612 b339 b291 b411 b173 (neg2 b59)

theorem d11802 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b508 : v 508 := u3x0 (d11789 v h) b173 (neg2 b59)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b61 : ¬ v 61 := u5x4 (d11685 v h) (neg2 b508) (neg2 b3) (neg2 b6) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b548 : ¬ v 548 := u3x0 (d11792 v h) b173 (neg2 b59)
  have b21 : ¬ v 21 := u3x0 (d11794 v h) b173 (neg2 b59)
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b102 : v 102 := u5x0 (d11761 v h) b81 b21 b173 (neg2 b59)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b612 : ¬ v 612 := u3x0 (d11799 v h) b173 (neg2 b59)
  have b411 : v 411 := u3x0 (d11801 v h) b173 (neg2 b59)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b287 : ¬ v 287 := u12x0 (d11767 v h) (neg2 b102) b547 b612 b548 b443 b355 b78 b444 (neg2 b33) b173 (neg2 b59)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b339 : v 339 := u7x5 (d10080 v h) b19 (neg2 b86) b340 b337 (neg2 b335) b336
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b95 : ¬ v 95 := u3x1 h.g20.c1786 (neg2 b339) b35
  have b24 : v 24 := u6x0 (d10149 v h) (neg2 b317) (neg2 b86) b548 b547 b550
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b9 : v 9 := u4x1 (d11800 v h) b95 b173 (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d11803 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 612 ∨ v 328 ∨ ¬ v 5 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b133 : ¬ v 133 := u2x0 h.g8.c721 (neg2 b97)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b275 : ¬ v 275 := u4x1 (d10467 v h) b49 (neg2 b97) b592
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b542 : v 542 := u7x4 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 (neg2 b84) (neg2 b19)
  have b15 : v 15 := u3x2 h.g31.c2701 (neg2 b542) (neg2 b365)
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b134 : ¬ v 134 := u2x0 h.g8.c725 b56
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  exact u4x4 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51) (neg2 b54)

theorem d11804 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  exact u4x4 (d11567 v h) (neg2 b339) (neg2 b138) (neg2 b173) (neg2 b18)

theorem d11805 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b275 : ¬ v 275 := u4x1 (d10467 v h) b49 (neg2 b97) b592
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b133 : ¬ v 133 := u2x0 h.g8.c721 (neg2 b97)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b104 : ¬ v 104 := u6x2 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b173) (neg2 b69) (neg2 b9)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b612 : v 612 := u8x1 (d11803 v h) (neg2 b3) b328 (neg2 b5) b35 (neg2 b6) (neg2 b339) (neg2 b59)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b56 : ¬ v 56 := u4x3 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b51)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b134 : ¬ v 134 := u2x0 h.g8.c725 b56
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  exact u4x4 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51) (neg2 b54)

theorem d11806 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 253 ∨ v 35 ∨ ¬ v 41 ∨ ¬ v 6 ∨ v 252 ∨ ¬ v 3 ∨ ¬ v 51 ∨ ¬ v 19 ∨ v 10 ∨ ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b289 : v 289 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b61 : ¬ v 61 := u2x1 h.g16.c1395 (neg2 b289)
  have b81 : ¬ v 81 := u3x1 h.g16.c1400 (neg2 b289) b35
  have b382 : v 382 := u2x0 h.g37.c3253 (neg2 b82)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b56 : ¬ v 56 := u4x3 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b51)
  have b473 : ¬ v 473 := u2x0 h.g27.c2396 b48
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  exact u5x5 (d9948 v h) b61 (neg2 b382) b24 b473 b474

theorem d11808 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 98 ∨ ¬ v 6 ∨ ¬ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b133 : ¬ v 133 := u2x0 h.g8.c721 (neg2 b97)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  exact u4x4 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51) (neg2 b54)

theorem d11809 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 6 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b96 : ¬ v 96 := u3x1 h.g20.c1787 (neg2 b339) b43
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b275 : ¬ v 275 := u4x1 (d10467 v h) b49 (neg2 b97) b592
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b289 : ¬ v 289 := u11x0 (d11806 v h) b253 b35 (neg2 b41) (neg2 b6) b252 (neg2 b3) (neg2 b51) (neg2 b19) b10 (neg2 b72)
  have b5 : v 5 := u7x0 (d10023 v h) (neg2 b84) b292 b291 b289 b288 (neg2 b287)
  have b9 : ¬ v 9 := u7x1 (d11805 v h) (neg2 b5) b35 (neg2 b6) (neg2 b339) b10 (neg2 b59)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b58 : v 58 := u5x0 (d11808 v h) b98 (neg2 b6) (neg2 b339) (neg2 b59)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  exact u7x7 (d11388 v h) (neg2 b311) (neg2 b445) b539 b540 b542 (neg2 b84) (neg2 b19)

theorem d11810 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b35 : v 35 := u5x0 (d11809 v h) (neg2 b6) (neg2 b339) b10 (neg2 b59)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b53 : v 53 := u5x1 (d10237 v h) (neg2 b299) (neg2 b97) b592 b591
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b51) (neg2 b53)
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b509 : v 509 := u4x2 (d11740 v h) b33 b347 (neg2 b59)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d11811 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 78 ∨ ¬ v 35 ∨ v 158 ∨ v 149 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b22 : ¬ v 22 := u4x1 h.g4.c408 (neg2 b19) (neg2 b51) (neg2 b54)
  have b38 : ¬ v 38 := u4x1 h.g6.c548 (neg2 b35) (neg2 b51) (neg2 b54)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b18 : v 18 := u6x5 (d9812 v h) b78 (neg2 b73) b149 b147 b148
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  exact u4x4 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d11812 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 35 ∨ v 158 ∨ v 169 ∨ v 149 ∨ ¬ v 51 ∨ v 168 ∨ ¬ v 19 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b54 : ¬ v 54 := u8x0 (d11811 v h) b78 (neg2 b35) b158 b149 (neg2 b51) (neg2 b19) (neg2 b59)
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b50 : v 50 := u6x5 (d9828 v h) b78 (neg2 b77) b168 b169 b167
  have b34 : ¬ v 34 := u4x0 h.g6.c540 (neg2 b35) (neg2 b50) (neg2 b51)
  have b18 : ¬ v 18 := u4x0 h.g4.c400 (neg2 b19) (neg2 b50) (neg2 b51)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  exact u4x4 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d11813 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 35 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b92 : ¬ v 92 := u3x1 h.g20.c1783 (neg2 b339) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b78 : v 78 := u9x0 (d11812 v h) (neg2 b35) b158 b169 b149 (neg2 b51) b168 (neg2 b19) (neg2 b59)
  have b591 : ¬ v 591 := u2x0 h.g36.c3208 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b413 : v 413 := u3x2 (d8262 v h) (neg2 b78) b414
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b4 : v 4 := u6x1 (d10140 v h) (neg2 b281) b546 b544 b543 (neg2 b85)
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b54 : ¬ v 54 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g6.c534 (neg2 b35) (neg2 b49) (neg2 b51)
  have b50 : ¬ v 50 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b49)
  have b592 : v 592 := u5x3 (d10233 v h) b54 (neg2 b305) (neg2 b97) b591
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b60 : ¬ v 60 := u3x1 h.g36.c3224 (neg2 b592) b50
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b21 : v 21 := u5x0 (d10345 v h) (neg2 b347) b445 b443 b444
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d11814 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 41 ∨ ¬ v 445 ∨ ¬ v 35 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b92 : ¬ v 92 := u3x1 h.g20.c1783 (neg2 b339) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b78 : v 78 := u9x0 (d11812 v h) (neg2 b35) b158 b169 b149 (neg2 b51) b168 (neg2 b19) (neg2 b59)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b347 : ¬ v 347 := u3x1 h.g31.c2740 (neg2 b546) b10
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b33 : ¬ v 33 := u4x0 h.g6.c534 (neg2 b35) (neg2 b49) (neg2 b51)
  have b43 : ¬ v 43 := u4x1 h.g6.c562 (neg2 b41) (neg2 b49) (neg2 b51)
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b96 : ¬ v 96 := u3x1 h.g20.c1787 (neg2 b339) b43
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b304 : v 304 := u7x6 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b303
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b37 : v 37 := u3x2 h.g17.c1511 (neg2 b304) (neg2 b102)
  exact u4x4 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d11816 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b92 : ¬ v 92 := u3x1 h.g20.c1783 (neg2 b339) b6
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b78 : v 78 := u9x0 (d11812 v h) (neg2 b35) b158 b169 b149 (neg2 b51) b168 (neg2 b19) (neg2 b59)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b591 : ¬ v 591 := u2x0 h.g36.c3208 (neg2 b78)
  have b445 : v 445 := u6x0 (d11813 v h) (neg2 b35) b17 (neg2 b339) b10 (neg2 b59)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b414 : v 414 := u3x1 (d8262 v h) (neg2 b78) b413
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b46 : ¬ v 46 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b41)
  have b162 : ¬ v 162 := u2x0 h.g9.c843 b46
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b82 : ¬ v 82 := u6x0 (d9825 v h) (neg2 b76) b163 b162 b42 b164
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b49 : ¬ v 49 := u7x0 (d11814 v h) (neg2 b41) (neg2 b445) (neg2 b35) (neg2 b339) b10 (neg2 b59)
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b316 : v 316 := u5x1 (d10049 v h) b89 b312 b313 (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b39 : v 39 := u3x2 h.g18.c1603 (neg2 b316) (neg2 b102)
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d11817 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 287 ∨ v 35 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b414 : v 414 := u3x1 (d8262 v h) (neg2 b78) b413
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b33 : v 33 := u4x0 (d11740 v h) b347 b509 (neg2 b59)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d11818 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 353 ∨ ¬ v 287 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u5x0 (d11816 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b78 : ¬ v 78 := u6x0 (d11817 v h) (neg2 b287) b35 (neg2 b339) b10 (neg2 b59)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b92 : ¬ v 92 := u3x1 h.g20.c1783 (neg2 b339) b6
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b33 : v 33 := u4x0 (d11740 v h) b347 b509 (neg2 b59)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b157 : ¬ v 157 := u4x1 (d10551 v h) (neg2 b33) (neg2 b12) (neg2 b59)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b41)
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d11819 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 414 ∨ ¬ v 353 ∨ ¬ v 287 ∨ v 35 ∨ v 6 ∨ ¬ v 102 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b61 : ¬ v 61 := u5x1 (d11437 v h) b35 (neg2 b102) b614 (neg2 b287)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b508 : v 508 := u5x3 (d10120 v h) b38 (neg2 b353) b509 b507
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  exact u2x2 h.g29.c2551 (neg2 b508) b63

theorem d11820 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 353 ∨ ¬ v 287 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b35 : ¬ v 35 := u5x0 (d11816 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b414 : ¬ v 414 := u7x0 (d11818 v h) (neg2 b353) (neg2 b287) b17 (neg2 b339) b10 (neg2 b59)
  have b38 : v 38 := u8x0 (d11819 v h) b414 (neg2 b353) (neg2 b287) b35 b6 (neg2 b102) b10
  have b78 : ¬ v 78 := u6x0 (d11817 v h) (neg2 b287) b35 (neg2 b339) b10 (neg2 b59)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b92 : ¬ v 92 := u3x1 h.g20.c1783 (neg2 b339) b6
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b33 : ¬ v 33 := u4x2 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b38)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b16 : ¬ v 16 := u4x1 h.g3.c251 (neg2 b12) (neg2 b38) (neg2 b40)
  have b46 : ¬ v 46 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b41)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b162 : ¬ v 162 := u2x0 h.g9.c843 b46
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b543 : ¬ v 543 := u2x0 h.g31.c2708 (neg2 b81)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b41) (neg2 b42)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b544 : v 544 := u6x3 (d10141 v h) b6 (neg2 b287) b546 b543 (neg2 b85)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d11821 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ v 546 ∨ v 12 ∨ v 414 ∨ ¬ v 287 ∨ v 6 ∨ ¬ v 85 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b64 : ¬ v 64 := u5x0 (d10419 v h) b12 b414 b413 b411
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  exact u6x6 (d10141 v h) b6 (neg2 b287) b546 b544 b543 (neg2 b85)

theorem d11822 (v : Nat → Prop) (h : Inputs v) : v 546 ∨ v 12 ∨ v 10 ∨ v 414 ∨ ¬ v 287 ∨ v 6 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : ¬ v 546 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : v 411 := u8x0 (d11821 v h) b546 b12 b414 (neg2 b287) b6 (neg2 b85) b10
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  exact u6x6 (d11552 v h) b6 b546 b543 (neg2 b85) (neg2 b61) (neg2 b287)

theorem d11823 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 522 ∨ v 521 ∨ v 35 ∨ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inl z))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  exact u5x5 (d9983 v h) (neg2 b61) b379 b35 b522 b521

theorem d11824 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 287 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b35 : ¬ v 35 := u5x0 (d11816 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b414 : ¬ v 414 := u7x0 (d11818 v h) (neg2 b353) (neg2 b287) b17 (neg2 b339) b10 (neg2 b59)
  have b12 : ¬ v 12 := u7x0 (d11820 v h) (neg2 b353) (neg2 b287) b17 (neg2 b339) b10 (neg2 b59)
  have b546 : v 546 := u7x0 (d11822 v h) b12 b10 b414 (neg2 b287) b6 (neg2 b85)
  have b347 : ¬ v 347 := u3x1 h.g31.c2740 (neg2 b546) b10
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b411 : ¬ v 411 := u6x0 (d11823 v h) b522 b521 b35 b6 b10
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b377 : ¬ v 377 := u5x1 (d9980 v h) b63 b35 b522 b521
  exact u2x2 h.g26.c2275 b377 b61

theorem d11825 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 411 ∨ v 546 ∨ ¬ v 287 ∨ v 35 ∨ v 6 ∨ ¬ v 85 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b543 : v 543 := u6x2 (d11552 v h) b6 b546 (neg2 b85) (neg2 b61) (neg2 b287)
  have b414 : v 414 := u5x2 (d10427 v h) (neg2 b61) b6 b413 b411
  have b379 : ¬ v 379 := u3x1 h.g31.c2715 (neg2 b543) b10
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b522 : v 522 := u5x3 (d9983 v h) (neg2 b61) b379 b35 b521
  exact u2x2 h.g30.c2605 (neg2 b522) b347

theorem d11826 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ ¬ v 287 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b353 : ¬ v 353 := u6x0 (d11824 v h) (neg2 b287) b17 (neg2 b339) b10 (neg2 b59)
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b35 : ¬ v 35 := u5x0 (d11816 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b78 : ¬ v 78 := u6x0 (d11817 v h) (neg2 b287) b35 (neg2 b339) b10 (neg2 b59)
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b92 : ¬ v 92 := u3x1 h.g20.c1783 (neg2 b339) b6
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b61 : ¬ v 61 := u8x0 (d11825 v h) b411 b546 (neg2 b287) b35 b6 (neg2 b85) b10
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b544 : v 544 := u6x3 (d10141 v h) b6 (neg2 b287) b546 b543 (neg2 b85)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b12 : v 12 := u7x1 (d11822 v h) b546 b10 b414 (neg2 b287) b6 (neg2 b85)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b42 : ¬ v 42 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b41)
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d11827 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u5x0 (d11816 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b353 : ¬ v 353 := u6x0 (d11824 v h) (neg2 b287) b17 (neg2 b339) b10 (neg2 b59)
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b411 : v 411 := u6x0 (d11826 v h) (neg2 b287) b17 (neg2 b339) b10 (neg2 b59)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b522 : v 522 := u6x1 (d11823 v h) (neg2 b411) b521 b35 b6 b10
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b347 : v 347 := u2x1 h.g30.c2605 (neg2 b522)
  have b543 : v 543 := u6x2 (d11552 v h) b6 b546 (neg2 b85) (neg2 b61) (neg2 b287)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b380 : v 380 := u2x1 h.g31.c2703 (neg2 b543)
  have b4 : v 4 := u3x2 h.g31.c2712 (neg2 b543) (neg2 b376)
  have b12 : v 12 := u7x1 (d11822 v h) b546 b10 b414 (neg2 b287) b6 (neg2 b85)
  have b11 : v 11 := u7x2 (d11073 v h) b414 b413 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d11828 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b287 : ¬ v 287 := u5x0 (d11827 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b35 : ¬ v 35 := u5x0 (d11816 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b521 : v 521 := u6x2 (d11823 v h) (neg2 b411) b522 b35 b6 b10
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b41 : ¬ v 41 := u4x0 h.g6.c562 (neg2 b43) (neg2 b49) (neg2 b51)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b321 : ¬ v 321 := u3x0 h.g18.c1642 (neg2 b97) b56
  exact u5x5 (d10056 v h) b89 (neg2 b317) b318 b319 b321

theorem d11829 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : ¬ v 411 := u5x0 (d11828 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b287 : ¬ v 287 := u5x0 (d11827 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b35 : ¬ v 35 := u5x0 (d11816 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b413 : v 413 := u5x3 (d10427 v h) (neg2 b61) b6 b414 b411
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b34 : v 34 := u5x1 (d10278 v h) (neg2 b281) b614 b612 (neg2 b102)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b507 : v 507 := u5x4 (d10121 v h) b35 (neg2 b335) b509 b508
  have b321 : ¬ v 321 := u3x0 h.g18.c1642 (neg2 b97) b56
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  exact u5x5 (d7014 v h) (neg2 b89) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)

theorem d11830 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 377 ∨ v 546 ∨ v 522 ∨ v 35 ∨ v 6 ∨ ¬ v 85 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b299 : v 299 := u2x1 h.g30.c2602 (neg2 b521)
  exact u6x6 (d10139 v h) b10 (neg2 b299) b546 b544 b543 (neg2 b85)

theorem d11831 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 543 ∨ v 411 ∨ ¬ v 49 ∨ v 546 ∨ v 414 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 169 ∨ v 168 ∨ v 10 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b544 : v 544 := u6x3 (d10139 v h) b10 (neg2 b299) b546 b543 (neg2 b85)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b50 : ¬ v 50 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b49)
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  exact u2x2 h.g10.c857 (neg2 b167) b54

theorem d11832 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b35 : ¬ v 35 := u5x0 (d11816 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b287 : ¬ v 287 := u5x0 (d11827 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b411 : ¬ v 411 := u5x0 (d11828 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b377 : v 377 := u5x0 (d11829 v h) b17 (neg2 b339) b10 (neg2 b59)
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b299 : ¬ v 299 := u12x0 (d11831 v h) b543 b411 (neg2 b49) b546 b414 (neg2 b3) (neg2 b85) b169 b168 b10 (neg2 b77)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b508 : v 508 := u5x3 (d10121 v h) b35 (neg2 b335) b509 b507
  have b63 : v 63 := u5x0 (d9980 v h) (neg2 b377) b35 b522 b521
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b612 : v 612 := u5x3 (d10272 v h) b38 (neg2 b305) b614 (neg2 b102)
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d11833 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 546 ∨ v 414 ∨ v 543 ∨ v 411 ∨ v 592 ∨ v 591 ∨ ¬ v 85 ∨ ¬ v 97 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b54 : v 54 := u5x0 (d10233 v h) (neg2 b305) (neg2 b97) b592 b591
  have b4 : v 4 := u6x1 (d10140 v h) (neg2 b281) b546 b544 b543 (neg2 b85)
  have b50 : v 50 := u5x1 (d10234 v h) (neg2 b281) (neg2 b97) b592 b591
  exact u4x4 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b50) (neg2 b54)

theorem d11834 (v : Nat → Prop) (h : Inputs v) : v 299 ∨ v 63 ∨ v 522 ∨ ¬ v 377 ∨ v 514 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : ¬ v 299 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b33 : v 33 := u4x3 (d9771 v h) (neg2 b59) b513 b514
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  exact u4x4 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d11835 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 377 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : v 17 := u4x0 (d11832 v h) (neg2 b339) b10 (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b63 : ¬ v 63 := u10x0 (d11833 v h) b546 b414 b543 b411 b592 b591 (neg2 b85) (neg2 b97) b10
  have b299 : v 299 := u8x0 (d11834 v h) b63 b522 (neg2 b377) b514 (neg2 b17) (neg2 b19) (neg2 b59)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b544 : v 544 := u6x3 (d10139 v h) b10 (neg2 b299) b546 b543 (neg2 b85)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b18 : ¬ v 18 := u4x3 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d11836 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 379 ∨ v 61 ∨ v 462 ∨ v 592 ∨ v 591 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 97 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b53 : v 53 := u5x1 (d10237 v h) (neg2 b299) (neg2 b97) b592 b591
  have b21 : v 21 := u5x2 (d9936 v h) b61 (neg2 b379) b461 b462
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b51) (neg2 b53)

theorem d11837 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 414 ∨ ¬ v 33 ∨ ¬ v 544 ∨ v 411 ∨ v 158 ∨ ¬ v 3 ∨ v 159 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b157 : ¬ v 157 := u4x1 (d10551 v h) (neg2 b33) (neg2 b12) (neg2 b59)
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d11838 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 33 ∨ v 444 ∨ v 35 ∨ v 335 ∨ v 592 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 137 ∨ v 194 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 97 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u5x1 (d11303 v h) (neg2 b311) (neg2 b17) (neg2 b3) (neg2 b413)
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b50 : v 50 := u5x1 (d10234 v h) (neg2 b281) (neg2 b97) b592 b591
  have b443 : v 443 := u4x2 (d10342 v h) b335 b445 b444
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b18 : ¬ v 18 := u4x0 h.g4.c400 (neg2 b19) (neg2 b50) (neg2 b51)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  exact u2x2 h.g11.c965 (neg2 b192) b86

theorem d11839 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 377 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b335 : ¬ v 335 := u5x0 (d11835 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : v 17 := u4x0 (d11832 v h) (neg2 b339) b10 (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b92 : ¬ v 92 := u3x1 h.g20.c1783 (neg2 b339) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b35 : ¬ v 35 := u9x1 (d11812 v h) b78 b158 b169 b149 (neg2 b51) b168 (neg2 b19) (neg2 b59)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b299 : ¬ v 299 := u9x0 (d11836 v h) (neg2 b379) b61 b462 b592 b591 (neg2 b51) (neg2 b19) (neg2 b97)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x3 (d9771 v h) (neg2 b59) b513 b514
  have b413 : ¬ v 413 := u14x0 (d11838 v h) (neg2 b33) b444 b35 b335 b592 (neg2 b17) (neg2 b3) (neg2 b137) b194 (neg2 b51) (neg2 b19) (neg2 b97) (neg2 b75)
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  exact u9x9 (d11837 v h) b413 b414 (neg2 b33) (neg2 b544) b411 b158 (neg2 b3) b159 (neg2 b59)

theorem d11840 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 414 ∨ v 316 ∨ v 147 ∨ v 23 ∨ v 470 ∨ v 411 ∨ ¬ v 311 ∨ ¬ v 17 ∨ v 6 ∨ ¬ v 137 ∨ v 149 ∨ ¬ v 69 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b470 : ¬ v 470 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b469 : ¬ v 469 := u2x0 h.g27.c2384 (neg2 b311)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b18 : v 18 := u6x5 (d9812 v h) b78 (neg2 b73) b149 b147 b148
  have b381 : ¬ v 381 := u5x1 (d9944 v h) b61 b23 b470 b469
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b313 : v 313 := u5x3 (d10049 v h) b89 b316 b312 (neg2 b311)
  exact u2x2 h.g18.c1576 (neg2 b313) (neg2 b65)

theorem d11841 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 546 ∨ v 544 ∨ v 543 ∨ v 592 ∨ v 591 ∨ ¬ v 85 ∨ ¬ v 97 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b54 : v 54 := u5x0 (d10233 v h) (neg2 b305) (neg2 b97) b592 b591
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b4 : v 4 := u6x1 (d10140 v h) (neg2 b281) b546 b544 b543 (neg2 b85)
  have b50 : v 50 := u5x1 (d10234 v h) (neg2 b281) (neg2 b97) b592 b591
  exact u4x4 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b50) (neg2 b54)

theorem d11842 (v : Nat → Prop) (h : Inputs v) : v 546 ∨ ¬ v 377 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : ¬ v 546 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b544 : ¬ v 544 := u5x0 (d11839 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b335 : ¬ v 335 := u5x0 (d11835 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : v 17 := u4x0 (d11832 v h) (neg2 b339) b10 (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b469 : ¬ v 469 := u2x0 h.g27.c2384 (neg2 b311)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b14 : v 14 := u6x0 (d10137 v h) (neg2 b311) b546 b544 b543 (neg2 b85)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b54 : v 54 := u5x0 (d10233 v h) (neg2 b305) (neg2 b97) b592 b591
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b33 : v 33 := u4x3 (d9771 v h) (neg2 b59) b513 b514
  have b22 : ¬ v 22 := u4x1 h.g4.c408 (neg2 b19) (neg2 b51) (neg2 b54)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b413 : ¬ v 413 := u8x0 (d11841 v h) b546 b544 b543 b592 b591 (neg2 b85) (neg2 b97)
  have b414 : v 414 := u14x1 (d11840 v h) b413 b316 b147 b23 b470 b411 (neg2 b311) (neg2 b17) b6 (neg2 b137) b149 (neg2 b69) (neg2 b59)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b61 : ¬ v 61 := u8x0 (d11830 v h) (neg2 b377) b546 b522 b35 b6 (neg2 b85) b10
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b381 : ¬ v 381 := u5x1 (d9944 v h) b61 b23 b470 b469
  exact u2x2 h.g33.c2950 b381 b65

theorem d11843 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 414 ∨ ¬ v 377 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u4x0 (d11832 v h) (neg2 b339) b10 (neg2 b59)
  have b546 : v 546 := u5x0 (d11842 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  have b18 : ¬ v 18 := u4x3 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b17)
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b575 : ¬ v 575 := u2x0 h.g34.c3043 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b578 : ¬ v 578 := u3x0 h.g35.c3079 (neg2 b353) b22
  have b347 : ¬ v 347 := u3x1 h.g31.c2740 (neg2 b546) b10
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b335 : ¬ v 335 := u5x0 (d11835 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b469 : ¬ v 469 := u2x0 h.g27.c2384 (neg2 b311)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b65 : ¬ v 65 := u5x0 (d9945 v h) (neg2 b381) b23 b470 b469
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b51) (neg2 b53)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  exact u8x8 (d11834 v h) b299 b63 b522 (neg2 b377) b514 (neg2 b17) (neg2 b19) (neg2 b59)

theorem d11844 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 377 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b546 : v 546 := u5x0 (d11842 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : v 17 := u4x0 (d11832 v h) (neg2 b339) b10 (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b620 : ¬ v 620 := u3x0 h.g39.c3520 (neg2 b59) b49
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b4 : v 4 := u3x2 h.g31.c2737 (neg2 b546) (neg2 b329)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b17)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b23 : v 23 := u6x0 (d11843 v h) (neg2 b414) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b55 : ¬ v 55 := u4x3 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b51)
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b104 : ¬ v 104 := u5x2 (d10290 v h) b55 (neg2 b311) b620 b619
  have b60 : v 60 := u5x0 (d9920 v h) (neg2 b381) b438 b14 b437
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  exact u6x6 (d10070 v h) b90 b334 b331 (neg2 b329) b333 b330

theorem d11845 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ ¬ v 377 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b414 : ¬ v 414 := u5x0 (d11844 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b546 : v 546 := u5x0 (d11842 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b347 : ¬ v 347 := u3x1 h.g31.c2740 (neg2 b546) b10
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b335 : ¬ v 335 := u5x0 (d11835 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : v 17 := u4x0 (d11832 v h) (neg2 b339) b10 (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b61 : ¬ v 61 := u5x0 (d10427 v h) b6 b414 b413 b411
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b299 : v 299 := u8x0 (d11834 v h) b63 b522 (neg2 b377) b514 (neg2 b17) (neg2 b19) (neg2 b59)
  exact u9x9 (d11836 v h) (neg2 b299) (neg2 b379) b61 b462 b592 b591 (neg2 b51) (neg2 b19) (neg2 b97)

theorem d11846 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b17 : v 17 := u4x0 (d11832 v h) (neg2 b339) b10 (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b275 : ¬ v 275 := u4x1 (d10467 v h) b49 (neg2 b97) b592
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b335 : ¬ v 335 := u5x0 (d11835 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b546 : v 546 := u5x0 (d11842 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b347 : ¬ v 347 := u3x1 h.g31.c2740 (neg2 b546) b10
  have b413 : v 413 := u5x0 (d11845 v h) (neg2 b377) (neg2 b339) b10 (neg2 b59)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b375 : ¬ v 375 := u4x2 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b413)
  have b50 : v 50 := u5x1 (d10234 v h) (neg2 b281) (neg2 b97) b592 b591
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b5 : ¬ v 5 := u4x1 h.g1.c148 (neg2 b2) (neg2 b50) (neg2 b51)
  have b33 : v 33 := u4x0 (d11740 v h) b347 b509 (neg2 b59)
  have b373 : v 373 := u5x4 (d10304 v h) b5 (neg2 b377) b374 b375
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b444 : v 444 := u14x2 (d11838 v h) (neg2 b413) (neg2 b33) b35 b335 b592 (neg2 b17) (neg2 b3) (neg2 b137) b194 (neg2 b51) (neg2 b19) (neg2 b97) (neg2 b75)
  exact u2x2 h.g26.c2299 (neg2 b444) b61

theorem d11847 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b70 : ¬ v 70 := u2x0 (d9102 v h) (neg2 b339)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b137 : v 137 := u3x0 (d11804 v h) (neg2 b339) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b6 : ¬ v 6 := u4x0 (d11810 v h) (neg2 b339) b10 (neg2 b59)
  have b92 : ¬ v 92 := u3x1 h.g20.c1783 (neg2 b339) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b17 : v 17 := u4x0 (d11832 v h) (neg2 b339) b10 (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b377 : ¬ v 377 := u4x0 (d11846 v h) (neg2 b339) b10 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b35 : ¬ v 35 := u9x1 (d11812 v h) b78 b158 b169 b149 (neg2 b51) b168 (neg2 b19) (neg2 b59)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b15 : v 15 := u6x0 (d10059 v h) (neg2 b84) (neg2 b317) b318 b319 b321
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  have b56 : v 56 := u5x0 (d10238 v h) (neg2 b317) (neg2 b97) b592 b591
  have b18 : ¬ v 18 := u5x3 (d11592 v h) (neg2 b89) (neg2 b137) (neg2 b69) (neg2 b17)
  have b50 : ¬ v 50 := u4x2 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b56)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  exact u4x4 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51) (neg2 b54)

theorem d11848 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 97 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b35 : ¬ v 35 := u9x1 (d11812 v h) b78 b158 b169 b149 (neg2 b51) b168 (neg2 b19) (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b15 : v 15 := u6x0 (d10059 v h) (neg2 b84) (neg2 b317) b318 b319 b321
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  have b56 : v 56 := u5x0 (d10238 v h) (neg2 b317) (neg2 b97) b592 b591
  have b18 : ¬ v 18 := u5x3 (d11592 v h) (neg2 b89) (neg2 b137) (neg2 b69) (neg2 b17)
  have b50 : ¬ v 50 := u4x2 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b56)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  exact u4x4 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b51) (neg2 b54)

theorem d11849 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b3 : ¬ v 3 := u8x0 (d11848 v h) (neg2 b97) (neg2 b51) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  exact u3x3 h.g9.c773 (neg2 b138) (neg2 b97) b50

theorem d11850 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 90 ∨ v 620 ∨ v 418 ∨ v 619 ∨ ¬ v 51 ∨ ¬ v 19 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b417 : v 417 := u4x3 (d9729 v h) (neg2 b59) b3 b418
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b104 : ¬ v 104 := u5x2 (d10291 v h) (neg2 b281) b50 b620 b619
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  exact u5x5 (d10105 v h) b90 b364 (neg2 b359) b361 b360

theorem d11851 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b620 : ¬ v 620 := u3x0 h.g39.c3520 (neg2 b59) b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b97 : ¬ v 97 := u7x0 (d11849 v h) (neg2 b51) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b3 : v 3 := u9x0 (d11850 v h) b90 b620 b418 b619 (neg2 b51) (neg2 b19) b377 (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b35 : ¬ v 35 := u9x1 (d11812 v h) b78 b158 b169 b149 (neg2 b51) b168 (neg2 b19) (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b86 : ¬ v 86 := u6x1 (d10060 v h) b24 (neg2 b317) b318 b319 b321
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b267 : ¬ v 267 := u2x0 h.g14.c1256 (neg2 b89)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b43 : ¬ v 43 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b199 : ¬ v 199 := u2x0 h.g11.c987 b48
  have b269 : ¬ v 269 := u2x0 h.g14.c1263 b48
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b45 : v 45 := u6x4 (d9896 v h) b81 (neg2 b76) b268 b267 b269
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b41) (neg2 b45)
  have b33 : ¬ v 33 := u4x0 h.g6.c510 (neg2 b39) (neg2 b41) (neg2 b47)
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d11852 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 614 ∨ ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b86 : ¬ v 86 := u6x1 (d10060 v h) b24 (neg2 b317) b318 b319 b321
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b267 : ¬ v 267 := u2x0 h.g14.c1256 (neg2 b89)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b43 : ¬ v 43 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b199 : ¬ v 199 := u2x0 h.g11.c987 b48
  have b269 : ¬ v 269 := u2x0 h.g14.c1263 b48
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b45 : v 45 := u6x4 (d9896 v h) b81 (neg2 b76) b268 b267 b269
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b41) (neg2 b45)
  have b33 : ¬ v 33 := u4x0 h.g6.c510 (neg2 b39) (neg2 b41) (neg2 b47)
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d11853 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 35 ∨ v 614 ∨ ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b513 : v 513 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b43 : ¬ v 43 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b41)
  have b21 : ¬ v 21 := u4x1 h.g4.c351 (neg2 b19) (neg2 b35) (neg2 b37)
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : v 16 := u6x0 (d10057 v h) (neg2 b85) (neg2 b317) b318 b319 b321
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d11854 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b51 : ¬ v 51 := u6x0 (d11851 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b35 : v 35 := u8x0 (d11852 v h) b614 (neg2 b3) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b513 : ¬ v 513 := u8x0 (d11853 v h) (neg2 b35) b614 (neg2 b3) (neg2 b19) (neg2 b17) b377 (neg2 b59)
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b347 : v 347 := u2x1 h.g29.c2583 (neg2 b514)
  have b352 : v 352 := u6x1 (d10091 v h) b90 (neg2 b347) b349 b351 b348
  have b37 : v 37 := u3x2 h.g21.c1883 (neg2 b352) (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g4.c351 (neg2 b19) (neg2 b35) (neg2 b37)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c354 (neg2 b19) (neg2 b24) (neg2 b35)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b321 : v 321 := u6x5 (d10057 v h) b16 (neg2 b85) (neg2 b317) b318 b319
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b95 : ¬ v 95 := u3x1 h.g18.c1641 (neg2 b321) b40
  exact u2x2 h.g14.c1216 (neg2 b253) b95

theorem d11855 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 22 ∨ v 158 ∨ ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  exact u3x3 h.g10.c906 (neg2 b173) (neg2 b91) b5

theorem d11856 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b51 : ¬ v 51 := u6x0 (d11851 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b90 : v 90 := u7x0 (d11854 v h) (neg2 b3) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b202 : ¬ v 202 := u2x0 h.g11.c994 (neg2 b90)
  have b272 : ¬ v 272 := u2x0 h.g14.c1270 (neg2 b90)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  have b18 : ¬ v 18 := u5x4 (d11611 v h) (neg2 b90) (neg2 b69) (neg2 b137) (neg2 b17)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b35 : ¬ v 35 := u8x0 (d11855 v h) (neg2 b22) b158 (neg2 b2) (neg2 b19) (neg2 b17) b377 (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b614 : v 614 := u8x1 (d11852 v h) b35 (neg2 b3) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b15 : v 15 := u6x0 (d10115 v h) (neg2 b84) (neg2 b365) b367 b366 b369
  have b16 : v 16 := u6x0 (d10113 v h) (neg2 b85) (neg2 b365) b367 b366 b369
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b204 : ¬ v 204 := u2x0 h.g11.c1001 b56
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b53 : v 53 := u6x4 (d9900 v h) b81 (neg2 b77) b273 b272 b274
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b49) (neg2 b53)
  have b33 : ¬ v 33 := u4x0 h.g6.c538 (neg2 b39) (neg2 b49) (neg2 b55)
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d11857 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 304 ∨ v 352 ∨ v 33 ∨ v 303 ∨ v 351 ∨ ¬ v 84 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b509 : v 509 := u4x2 (d11740 v h) b33 b347 (neg2 b59)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d11858 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 21 ∨ v 224 ∨ v 33 ∨ v 303 ∨ ¬ v 92 ∨ ¬ v 6 ∨ ¬ v 18 ∨ v 351 ∨ ¬ v 19 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b9 : v 9 := u9x0 (d11857 v h) b304 b352 b33 b303 b351 (neg2 b84) b377 (neg2 b59)
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  exact u3x3 h.g12.c1045 (neg2 b208) (neg2 b92) b8

theorem d11859 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 334 ∨ v 286 ∨ v 285 ∨ v 3 ∨ v 333 ∨ ¬ v 84 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10474 v h) (neg2 b59) b3 b414 b413

theorem d11860 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u6x0 (d11856 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b51 : ¬ v 51 := u6x0 (d11851 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b34 : ¬ v 34 := u12x0 (d11858 v h) (neg2 b21) b224 b33 b303 (neg2 b92) (neg2 b6) (neg2 b18) b351 (neg2 b19) b377 (neg2 b59)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b2 : v 2 := u9x0 (d11859 v h) b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b521 : v 521 := u5x4 (d9983 v h) (neg2 b61) b379 b35 b522
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b41 : ¬ v 41 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b43)
  have b127 : v 127 := u6x2 (d9800 v h) b58 (neg2 b76) b128 b129 b41
  exact u2x2 h.g8.c705 (neg2 b127) b46

theorem d11861 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 17 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  exact u3x3 h.g12.c1045 (neg2 b208) (neg2 b92) b8

theorem d11862 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b3 : ¬ v 3 := u6x0 (d11856 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b51 : ¬ v 51 := u6x0 (d11851 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b33 : v 33 := u7x0 (d11860 v h) b35 (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b2 : v 2 := u9x0 (d11859 v h) b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b20 : ¬ v 20 := u7x0 (d11861 v h) (neg2 b33) (neg2 b92) (neg2 b6) (neg2 b19) (neg2 b17) (neg2 b59)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b7 : ¬ v 7 := u4x0 h.g1.c105 (neg2 b13) (neg2 b36) (neg2 b39)
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11863 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b51 : ¬ v 51 := u6x0 (d11851 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b3 : ¬ v 3 := u6x0 (d11856 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b35 : v 35 := u6x0 (d11862 v h) (neg2 b19) (neg2 b17) b377 b10 (neg2 b59)
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b2 : v 2 := u9x0 (d11859 v h) b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b37 : ¬ v 37 := u4x3 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b35)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  exact u9x9 (d11857 v h) b9 b304 b352 b33 b303 b351 (neg2 b84) b377 (neg2 b59)

theorem d11864 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 34 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 92 ∨ v 81 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b69 : v 69 := u4x3 (d10472 v h) b3 (neg2 b72) b68
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x2 (d10474 v h) (neg2 b59) b3 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11865 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 21 ∨ v 267 ∨ ¬ v 69 ∨ ¬ v 16 ∨ ¬ v 3 ∨ v 34 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 81 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b137 : ¬ v 137 := u5x1 (d11592 v h) (neg2 b89) (neg2 b69) (neg2 b18) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b269 : ¬ v 269 := u2x0 h.g14.c1263 b48
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b268 : v 268 := u6x2 (d9896 v h) b81 (neg2 b76) b267 b45 b269
  exact u2x2 h.g14.c1258 (neg2 b268) b95

theorem d11866 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 16 ∨ ¬ v 3 ∨ v 34 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b89 : ¬ v 89 := u11x0 (d11865 v h) (neg2 b21) b267 (neg2 b69) (neg2 b16) (neg2 b3) b34 (neg2 b18) (neg2 b17) b81 (neg2 b59)
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b90 : v 90 := u5x0 (d10112 v h) (neg2 b365) b367 b366 b369
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b137 : ¬ v 137 := u5x2 (d11611 v h) (neg2 b90) (neg2 b69) (neg2 b17) (neg2 b18)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b273 : v 273 := u6x2 (d9900 v h) b81 (neg2 b77) b272 b53 b274
  exact u2x2 h.g14.c1272 (neg2 b273) b95

theorem d11867 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 3 ∨ v 34 ∨ ¬ v 18 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b69 : ¬ v 69 := u10x0 (d11866 v h) (neg2 b16) (neg2 b3) b34 (neg2 b18) b33 (neg2 b102) (neg2 b17) b377 (neg2 b59)
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b5 : v 5 := u2x1 (d9093 v h) (neg2 b70)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11868 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 542 ∨ v 305 ∨ ¬ v 84 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  exact u5x5 (d10127 v h) b305 b542 b540 b539 (neg2 b84)

theorem d11869 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 18 ∨ ¬ v 84 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b354 : ¬ v 354 := u2x0 h.g21.c1887 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b306 : ¬ v 306 := u2x0 h.g17.c1515 (neg2 b59)
  have b3 : v 3 := u8x0 (d11864 v h) b34 (neg2 b35) b33 (neg2 b92) b81 b10 (neg2 b59)
  have b16 : ¬ v 16 := u11x0 (d11867 v h) (neg2 b3) b34 (neg2 b18) (neg2 b84) b33 (neg2 b102) (neg2 b6) (neg2 b17) b377 (neg2 b59)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b69 : ¬ v 69 := u3x0 h.g7.c626 (neg2 b88) b33
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b1 : v 1 := u5x0 (d11868 v h) b542 b305 (neg2 b84) (neg2 b59)
  exact u2x2 (d9097 v h) (neg2 b70) (neg2 b1)

theorem d11870 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 1 ∨ ¬ v 84 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11871 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 18 ∨ ¬ v 84 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b34 : v 34 := u10x0 (d11869 v h) (neg2 b18) (neg2 b84) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b3 : ¬ v 3 := u9x0 (d11870 v h) (neg2 b16) (neg2 b1) (neg2 b84) b612 (neg2 b102) (neg2 b17) b377 (neg2 b59)
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b334 : ¬ v 334 := u3x0 h.g19.c1744 (neg2 b98) b2
  have b286 : ¬ v 286 := u3x0 h.g15.c1372 (neg2 b98) b2
  exact u9x9 (d11859 v h) b2 b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)

theorem d11872 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 98 ∨ v 3 ∨ v 285 ∨ v 333 ∨ ¬ v 84 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1744 (neg2 b98) b2
  have b286 : ¬ v 286 := u3x0 h.g15.c1372 (neg2 b98) b2
  exact u9x9 (d11859 v h) b2 b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)

theorem d11873 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 22 ∨ v 1 ∨ ¬ v 34 ∨ ¬ v 84 ∨ ¬ v 35 ∨ v 328 ∨ v 280 ∨ v 33 ∨ v 124 ∨ ¬ v 92 ∨ v 291 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b91 : ¬ v 91 := u4x2 (d10460 v h) (neg2 b34) (neg2 b138) (neg2 b35)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b2 : v 2 := u8x0 (d11872 v h) (neg2 b98) b3 b285 b333 (neg2 b84) b377 (neg2 b59)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  exact u5x5 (d9943 v h) (neg2 b64) b377 b22 b466 b465

theorem d11874 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 34 ∨ ¬ v 18 ∨ ¬ v 92 ∨ ¬ v 17 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  exact u4x4 (d10313 v h) b36 b208 b207 b206

theorem d11875 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 18 ∨ ¬ v 84 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u10x0 (d11871 v h) (neg2 b18) (neg2 b84) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b34 : v 34 := u10x0 (d11869 v h) (neg2 b18) (neg2 b84) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u5x0 (d11863 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b3 : v 3 := u15x0 (d11873 v h) b22 b1 (neg2 b34) (neg2 b84) (neg2 b35) b328 b280 b33 b124 (neg2 b92) b291 b377 b339 (neg2 b59)
  have b20 : ¬ v 20 := u7x0 (d11874 v h) (neg2 b3) (neg2 b34) (neg2 b18) (neg2 b92) (neg2 b17) (neg2 b59)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b365 : ¬ v 365 := u6x2 (d10118 v h) b40 (neg2 b88) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10062 v h) b40 (neg2 b88) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11876 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 84 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b34 : v 34 := u10x0 (d11869 v h) (neg2 b18) (neg2 b84) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b22 : v 22 := u10x0 (d11875 v h) (neg2 b18) (neg2 b84) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b2 : v 2 := u3x0 (d7575 v h) (neg2 b91) (neg2 b59)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d11877 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 85 ∨ v 33 ∨ ¬ v 92 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : v 509 := u4x2 (d11740 v h) b33 b347 (neg2 b59)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d11878 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b354 : ¬ v 354 := u2x0 h.g21.c1887 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b306 : ¬ v 306 := u2x0 h.g17.c1515 (neg2 b59)
  have b18 : ¬ v 18 := u9x0 (d11876 v h) (neg2 b84) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b1 : ¬ v 1 := u9x2 (d11870 v h) (neg2 b3) (neg2 b16) (neg2 b84) b612 (neg2 b102) (neg2 b17) b377 (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b37 : v 37 := u7x0 (d11877 v h) (neg2 b85) b33 (neg2 b92) b377 b10 (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b37)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b353 : ¬ v 353 := u6x4 (d10104 v h) b12 (neg2 b92) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10047 v h) b12 (neg2 b92) b310 b307 b306
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  exact u5x5 (d11868 v h) b1 b542 b305 (neg2 b84) (neg2 b59)

theorem d11880 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 310 ∨ v 358 ∨ v 7 ∨ v 248 ∨ v 213 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 3 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b556 : ¬ v 556 := u3x0 h.g32.c2843 (neg2 b59) b33
  have b555 : ¬ v 555 := u2x0 (d8440 v h) b33
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b354 : ¬ v 354 := u2x0 h.g21.c1887 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b306 : ¬ v 306 := u2x0 h.g17.c1515 (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : v 212 := u6x4 (d9856 v h) b80 (neg2 b57) b7 b213 b214
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b353 : ¬ v 353 := u6x4 (d10104 v h) b12 (neg2 b92) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10047 v h) b12 (neg2 b92) b310 b307 b306
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b558 : ¬ v 558 := u2x0 h.g33.c2858 b353
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b88 : ¬ v 88 := u5x4 (d10159 v h) b305 b558 b556 b555
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  exact u6x6 (d9880 v h) b81 (neg2 b57) b248 b249 b9 b247

theorem d11881 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b84 : ¬ v 84 := u8x0 (d11878 v h) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b5 : v 5 := u2x1 (d9093 v h) (neg2 b70)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b2 : v 2 := u2x1 (d9096 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b556 : ¬ v 556 := u3x0 h.g32.c2843 (neg2 b59) b33
  have b555 : ¬ v 555 := u2x0 (d8440 v h) b33
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b354 : ¬ v 354 := u2x0 h.g21.c1887 (neg2 b59)
  have b306 : ¬ v 306 := u2x0 h.g17.c1515 (neg2 b59)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b16 : ¬ v 16 := u15x0 (d11880 v h) b310 b358 b7 b248 b213 (neg2 b2) (neg2 b18) (neg2 b5) (neg2 b3) b33 (neg2 b92) (neg2 b17) b377 (neg2 b59)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b558 : ¬ v 558 := u2x0 h.g33.c2858 b353
  exact u5x5 (d10159 v h) b305 b558 b556 b555 (neg2 b88)

theorem d11882 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b84 : ¬ v 84 := u8x0 (d11878 v h) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u2x1 (d9093 v h) (neg2 b70)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b38 : v 38 := u8x0 (d11881 v h) (neg2 b35) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11883 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 7 ∨ ¬ v 16 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b84 : ¬ v 84 := u2x1 h.g12.c1062 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d9096 v h) (neg2 b70)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  exact u12x12 (d6618 v h) (neg2 b87) b298 b346 b28 b343 b295 b342 b294 b345 b297 b475 b476

theorem d11884 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 15 ∨ ¬ v 16 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11885 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 213 ∨ v 214 ∨ ¬ v 16 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b212 : ¬ v 212 := u6x0 (d11883 v h) b7 (neg2 b16) (neg2 b17) b377 (neg2 b59)
  exact u6x6 (d9856 v h) b80 (neg2 b57) b7 b213 b212 b214

theorem d11886 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 9 ∨ v 272 ∨ ¬ v 5 ∨ ¬ v 16 ∨ v 273 ∨ ¬ v 6 ∨ v 81 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : ¬ v 56 := u4x3 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b51)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  exact u6x6 (d9900 v h) b81 (neg2 b77) b273 b272 b53 b274

theorem d11887 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 16 ∨ v 35 ∨ v 33 ∨ ¬ v 92 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b51 : ¬ v 51 := u9x0 (d11886 v h) (neg2 b9) b272 (neg2 b5) (neg2 b16) b273 (neg2 b6) b81 (neg2 b77)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b287 : ¬ v 287 := u5x4 (d11437 v h) b35 (neg2 b61) (neg2 b102) b614
  have b299 : ¬ v 299 := u5x1 (d10275 v h) b37 b614 b612 (neg2 b102)
  have b321 : v 321 := u6x5 (d10059 v h) b15 (neg2 b84) (neg2 b317) b318 b319
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b24 : v 24 := u3x2 h.g18.c1639 (neg2 b321) (neg2 b93)
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b379 : v 379 := u5x1 (d9983 v h) (neg2 b61) b35 b522 b521
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  exact u6x6 (d7388 v h) (neg2 b444) b411 (neg2 b16) (neg2 b24) (neg2 b173) (neg2 b59)

theorem d11888 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 16 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b35 : ¬ v 35 := u7x0 (d11882 v h) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : ¬ v 213 := u8x0 (d11884 v h) b15 (neg2 b16) b612 (neg2 b102) (neg2 b6) b377 (neg2 b59)
  have b7 : v 7 := u7x0 (d11885 v h) b213 b214 (neg2 b16) (neg2 b17) b377 (neg2 b59)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b69 : ¬ v 69 := u10x0 (d11887 v h) (neg2 b7) (neg2 b5) (neg2 b16) b35 b33 (neg2 b92) b377 b10 (neg2 b59)
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d9096 v h) (neg2 b70)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b88 : ¬ v 88 := u10x1 (d11219 v h) b37 b351 b303 b508 (neg2 b102) b301 b349 b507 (neg2 b61)
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d11889 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 15 ∨ ¬ v 84 ∨ v 612 ∨ ¬ v 102 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d11890 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 444 ∨ ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b411 : v 411 := u6x1 (d7388 v h) (neg2 b444) (neg2 b16) (neg2 b24) (neg2 b173) (neg2 b59)
  exact u2x2 (d8448 v h) (neg2 b411) b3

theorem d11891 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 21 ∨ ¬ v 15 ∨ v 224 ∨ ¬ v 69 ∨ ¬ v 16 ∨ v 243 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 80 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b8 : ¬ v 8 := u4x2 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b16)
  have b20 : ¬ v 20 := u4x2 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b21)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d11892 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 21 ∨ v 466 ∨ v 465 ∨ ¬ v 84 ∨ v 118 ∨ v 540 ∨ v 373 ∨ v 243 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b275 : ¬ v 275 := u7x0 (d7649 v h) b540 b476 b7 (neg2 b84) b25 b1
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b323 : ¬ v 323 := u7x0 (d7637 v h) b476 b540 b7 (neg2 b84) b25 b1
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b64 : ¬ v 64 := u5x0 (d9943 v h) b377 b22 b466 b465
  exact u2x2 h.g30.c2653 b380 b64

theorem d11893 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 21 ∨ v 262 ∨ ¬ v 16 ∨ v 263 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 81 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  exact u3x3 h.g9.c770 (neg2 b138) (neg2 b94) b26

theorem d11894 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b35 : ¬ v 35 := u7x0 (d11882 v h) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u5x0 (d11863 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b5 : ¬ v 5 := u8x0 (d11888 v h) (neg2 b16) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b24 : ¬ v 24 := u5x0 (d11890 v h) (neg2 b444) (neg2 b16) (neg2 b17) (neg2 b59)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b15 : v 15 := u7x1 (d11889 v h) b24 (neg2 b84) b612 (neg2 b102) b377 (neg2 b59)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b208 : ¬ v 208 := u9x0 (d11893 v h) (neg2 b21) b262 (neg2 b16) b263 (neg2 b92) (neg2 b17) b81 (neg2 b59)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b37 : ¬ v 37 := u4x2 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b38)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b9 : v 9 := u9x0 (d11857 v h) b304 b352 b33 b303 b351 (neg2 b84) b377 (neg2 b59)
  have b7 : ¬ v 7 := u12x0 (d11891 v h) (neg2 b9) (neg2 b21) (neg2 b15) b224 (neg2 b69) (neg2 b16) b243 (neg2 b92) (neg2 b17) b80 (neg2 b59)
  exact u14x14 (d11892 v h) (neg2 b101) b7 (neg2 b9) (neg2 b21) b466 b465 (neg2 b84) b118 b540 b373 b243 (neg2 b17) b377 (neg2 b59)

theorem d11895 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b35 : ¬ v 35 := u7x0 (d11882 v h) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b16 : ¬ v 16 := u7x0 (d11894 v h) b33 (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b122 : ¬ v 122 := u2x0 h.g8.c690 (neg2 b88)
  have b69 : ¬ v 69 := u3x0 h.g7.c626 (neg2 b88) b33
  have b37 : v 37 := u10x0 (d11219 v h) (neg2 b88) b351 b303 b508 (neg2 b102) b301 b349 b507 (neg2 b61)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b5 : v 5 := u2x1 (d9093 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d9096 v h) (neg2 b70)
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b31 : ¬ v 31 := u4x1 h.g5.c444 (neg2 b29) (neg2 b37) (neg2 b39)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b8 : ¬ v 8 := u6x2 (d6855 v h) b10 b27 (neg2 b5) (neg2 b3) (neg2 b2)
  have b87 : ¬ v 87 := u2x1 h.g7.c676 (neg2 b117)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d11896 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 20 ∨ ¬ v 88 ∨ ¬ v 12 ∨ v 369 ∨ v 321 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b365 : ¬ v 365 := u6x2 (d10118 v h) b40 (neg2 b88) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10062 v h) b40 (neg2 b88) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11897 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 418 ∨ v 414 ∨ v 286 ∨ v 34 ∨ ¬ v 138 ∨ ¬ v 18 ∨ ¬ v 88 ∨ ¬ v 17 ∨ v 283 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b413 : v 413 := u4x3 (d10474 v h) (neg2 b59) b3 b414
  have b417 : v 417 := u4x3 (d9729 v h) (neg2 b59) b3 b418
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b285 : v 285 := u7x6 (d10020 v h) (neg2 b88) b34 (neg2 b281) b286 b283 b282
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  exact u3x3 h.g9.c772 (neg2 b138) (neg2 b96) b42

theorem d11898 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u6x0 (d11895 v h) (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b329 : ¬ v 329 := u7x4 (d10076 v h) (neg2 b88) b34 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b3 : v 3 := u11x0 (d11897 v h) b418 b414 b286 b34 (neg2 b138) (neg2 b18) (neg2 b88) (neg2 b17) b283 (neg2 b59)
  have b20 : v 20 := u12x1 (d11896 v h) (neg2 b3) (neg2 b88) (neg2 b12) b369 b321 (neg2 b33) (neg2 b102) (neg2 b6) (neg2 b17) b377 (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  exact u3x3 h.g12.c1045 (neg2 b208) (neg2 b92) b8

theorem d11899 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 88 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b365 : ¬ v 365 := u6x2 (d10118 v h) b40 (neg2 b88) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10062 v h) b40 (neg2 b88) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d11900 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b3 : ¬ v 3 := u9x0 (d11899 v h) (neg2 b88) (neg2 b16) (neg2 b33) (neg2 b102) (neg2 b6) (neg2 b17) b377 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b329 : ¬ v 329 := u7x4 (d10076 v h) (neg2 b88) b34 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  exact u11x11 (d11897 v h) b3 b418 b414 b286 b34 (neg2 b138) (neg2 b18) (neg2 b88) (neg2 b17) b283 (neg2 b59)

theorem d11901 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 39 ∨ v 162 ∨ ¬ v 18 ∨ ¬ v 33 ∨ v 164 ∨ ¬ v 17 ∨ v 78 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b163 : v 163 := u6x2 (d9824 v h) b78 (neg2 b76) b162 b42 b164
  exact u2x2 h.g9.c846 (neg2 b163) b47

theorem d11902 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 33 ∨ v 169 ∨ v 164 ∨ v 159 ∨ ¬ v 17 ∨ v 78 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b41 : ¬ v 41 := u9x0 (d11901 v h) (neg2 b39) b162 (neg2 b18) (neg2 b33) b164 (neg2 b17) b78 (neg2 b76)
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b418 : v 418 := u4x2 (d9729 v h) (neg2 b59) b3 b417
  have b49 : v 49 := u2x1 h.g25.c2207 (neg2 b418)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  exact u2x2 h.g10.c860 (neg2 b168) b55

theorem d11903 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b243 : ¬ v 243 := u3x0 h.g13.c1183 (neg2 b92) b10
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b33 : v 33 := u6x0 (d11895 v h) (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b16 : v 16 := u6x0 (d11898 v h) (neg2 b92) (neg2 b17) b377 b10 (neg2 b59)
  have b88 : ¬ v 88 := u8x0 (d11900 v h) (neg2 b16) (neg2 b33) (neg2 b102) (neg2 b6) (neg2 b17) b377 (neg2 b59)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b3 : v 3 := u8x0 (d11902 v h) (neg2 b33) b169 b164 b159 (neg2 b17) b78 (neg2 b59)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b208 : ¬ v 208 := u9x0 (d11893 v h) (neg2 b21) b262 (neg2 b16) b263 (neg2 b92) (neg2 b17) b81 (neg2 b59)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b86 : ¬ v 86 := u2x1 h.g12.c1090 (neg2 b222)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b117 : ¬ v 117 := u2x0 h.g7.c676 (neg2 b87)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b28 : v 28 := u10x0 (d6570 v h) (neg2 b87) b343 b295 (neg2 b101) b345 b297 (neg2 b61) b475 b476
  have b118 : v 118 := u6x5 (d9793 v h) b58 (neg2 b74) b119 b117 b25
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36) (neg2 b39)

theorem d11904 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 243 ∨ ¬ v 21 ∨ v 224 ∨ ¬ v 69 ∨ ¬ v 17 ∨ v 80 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d11905 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 21 ∨ ¬ v 102 ∨ ¬ v 16 ∨ v 218 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 69 ∨ v 291 ∨ ¬ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b15 : v 15 := u7x1 (d11889 v h) b24 (neg2 b84) b612 (neg2 b102) b377 (neg2 b59)
  have b5 : ¬ v 5 := u4x0 h.g0.c18 (neg2 b15) (neg2 b6) (neg2 b16)
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b473 : ¬ v 473 := u2x0 h.g27.c2394 b287
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b66 : ¬ v 66 := u5x0 (d9951 v h) b377 b24 b473 b474
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b20 : v 20 := u8x0 (d11904 v h) b243 (neg2 b21) b224 (neg2 b69) (neg2 b17) b80 (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10032 v h) b8 (neg2 b85) b298 b295 b297 b294
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d11906 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 24 ∨ v 14 ∨ v 23 ∨ ¬ v 85 ∨ v 19 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b444 : v 444 := u12x4 (d5727 v h) b19 b337 b289 b443 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b575 : v 575 := u5x3 (d10199 v h) b311 b576 b578 (neg2 b93)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  exact u3x3 h.g35.c3055 (neg2 b575) (neg2 b382) b24

theorem d11907 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 33 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u5x0 (d11903 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : ¬ v 19 := u5x0 (d11863 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g4.c342 (neg2 b17) (neg2 b33) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b6 : v 6 := u8x0 (d11906 v h) b24 b14 b23 (neg2 b85) b19 b377 (neg2 b59)
  have b88 : ¬ v 88 := u8x0 (d11900 v h) (neg2 b16) (neg2 b33) (neg2 b102) (neg2 b6) (neg2 b17) b377 (neg2 b59)
  have b21 : ¬ v 21 := u14x1 (d11905 v h) (neg2 b6) (neg2 b102) (neg2 b16) b218 (neg2 b33) (neg2 b3) (neg2 b85) (neg2 b69) b291 (neg2 b17) b377 b339 (neg2 b59)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d11908 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 24 ∨ v 39 ∨ ¬ v 33 ∨ ¬ v 69 ∨ ¬ v 137 ∨ v 576 ∨ v 291 ∨ ¬ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b227 : ¬ v 227 := u2x0 h.g12.c1104 (neg2 b88)
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  have b575 : v 575 := u11x10 (d6337 v h) (neg2 b88) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b27 : v 27 := u11x10 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  exact u4x4 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d11909 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 21 ∨ v 224 ∨ ¬ v 69 ∨ ¬ v 17 ∨ v 80 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : v 243 := u8x1 (d11904 v h) b20 (neg2 b21) b224 (neg2 b69) (neg2 b17) b80 (neg2 b59)
  exact u4x4 (d10312 v h) (neg2 b243) b208 b207 b206

theorem d11910 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 149 ∨ ¬ v 33 ∨ ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 17 ∨ v 78 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b227 : v 227 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b87 : v 87 := u2x1 h.g12.c1103 (neg2 b227)
  have b38 : v 38 := u2x1 h.g12.c1105 (neg2 b227)
  have b18 : ¬ v 18 := u5x4 (d6976 v h) (neg2 b87) (neg2 b17) (neg2 b137) (neg2 b69)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d11911 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 39 ∨ ¬ v 33 ∨ ¬ v 69 ∨ ¬ v 137 ∨ v 576 ∨ v 291 ∨ ¬ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b21 : v 21 := u12x0 (d11908 v h) b24 b39 (neg2 b33) (neg2 b69) (neg2 b137) b576 b291 (neg2 b17) b377 b339 (neg2 b59)
  have b20 : v 20 := u7x0 (d11909 v h) (neg2 b21) b224 (neg2 b69) (neg2 b17) b80 (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b227 : ¬ v 227 := u8x0 (d11910 v h) b149 (neg2 b33) (neg2 b69) (neg2 b137) (neg2 b17) b78 (neg2 b59)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : v 229 := u6x3 (d9868 v h) b80 (neg2 b75) b36 b227 b228
  exact u2x2 h.g12.c1110 (neg2 b229) (neg2 b102)

theorem d11912 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u5x0 (d11903 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b19 : ¬ v 19 := u5x0 (d11863 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b39 : ¬ v 39 := u6x0 (d11907 v h) (neg2 b33) (neg2 b17) b377 b10 (neg2 b59)
  have b24 : v 24 := u11x0 (d11911 v h) b39 (neg2 b33) (neg2 b69) (neg2 b137) b576 b291 (neg2 b17) b377 b339 (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d11913 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 102 ∨ ¬ v 95 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u5x0 (d11912 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b92 : ¬ v 92 := u5x0 (d11903 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : v 509 := u4x2 (d11740 v h) b33 b347 (neg2 b59)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d11914 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 16 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b92 : ¬ v 92 := u5x0 (d11903 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b33 : ¬ v 33 := u5x0 (d11912 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b37 : v 37 := u7x0 (d11913 v h) (neg2 b102) (neg2 b95) (neg2 b17) b377 b10 (neg2 b59)
  have b27 : ¬ v 27 := u4x0 h.g5.c435 (neg2 b29) (neg2 b35) (neg2 b37)
  have b30 : ¬ v 30 := u4x1 h.g5.c443 (neg2 b29) (neg2 b37) (neg2 b38)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b5 : ¬ v 5 := u6x3 (d6855 v h) b10 b27 (neg2 b8) (neg2 b3) (neg2 b2)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d11915 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u5x0 (d11903 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b33 : ¬ v 33 := u5x0 (d11912 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b20 : v 20 := u6x0 (d11914 v h) b16 (neg2 b17) b377 b10 (neg2 b59)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b30 : ¬ v 30 := u5x1 (d9406 v h) (neg2 b173) (neg2 b38) (neg2 b95) (neg2 b94)
  have b102 : ¬ v 102 := u4x3 (d10271 v h) b317 b614 b612
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d11916 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 598 ∨ v 317 ∨ v 25 ∨ ¬ v 94 ∨ ¬ v 95 ∨ ¬ v 20 ∨ v 149 ∨ ¬ v 2 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u5x1 (d9406 v h) (neg2 b173) (neg2 b38) (neg2 b95) (neg2 b94)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b18 : v 18 := u6x5 (d9812 v h) b78 (neg2 b73) b149 b147 b148
  have b119 : v 119 := u6x2 (d9793 v h) b58 (neg2 b74) b117 b25 b118
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  exact u5x5 (d10239 v h) b317 (neg2 b98) b595 b596 b598

theorem d11918 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 118 ∨ ¬ v 35 ∨ ¬ v 21 ∨ v 369 ∨ v 321 ∨ v 149 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : v 124 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b40 : v 40 := u2x1 h.g8.c697 (neg2 b124)
  have b98 : v 98 := u2x1 h.g8.c695 (neg2 b124)
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b119 : ¬ v 119 := u2x0 h.g8.c683 b32
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b18 : v 18 := u6x5 (d9812 v h) b78 (neg2 b73) b149 b147 b148
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b595 : ¬ v 595 := u2x0 (d8413 v h) b1
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  exact u5x5 (d10239 v h) b317 (neg2 b98) b595 b596 b598

theorem d11919 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b92 : ¬ v 92 := u5x0 (d11903 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b24 : ¬ v 24 := u5x0 (d11915 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b33 : ¬ v 33 := u5x0 (d11912 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b20 : v 20 := u7x0 (d11909 v h) (neg2 b21) b224 (neg2 b69) (neg2 b17) b80 (neg2 b59)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b37 : ¬ v 37 := u8x1 (d11655 v h) (neg2 b20) (neg2 b95) b206 (neg2 b85) (neg2 b3) (neg2 b17) (neg2 b21)
  have b102 : ¬ v 102 := u7x1 (d11913 v h) b37 (neg2 b95) (neg2 b17) b377 b10 (neg2 b59)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b124 : ¬ v 124 := u15x0 (d11918 v h) (neg2 b29) (neg2 b27) b118 (neg2 b35) (neg2 b21) b369 b321 b149 (neg2 b2) (neg2 b69) (neg2 b137) (neg2 b17) b377 (neg2 b59)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b18 : v 18 := u6x5 (d9812 v h) b78 (neg2 b73) b149 b147 b148
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b598 : ¬ v 598 := u2x0 h.g37.c3288 b365
  exact u12x12 (d11916 v h) (neg2 b38) b598 b317 b25 (neg2 b94) (neg2 b95) (neg2 b20) b149 (neg2 b2) (neg2 b17) b377 (neg2 b59)

theorem d11920 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 16 ∨ v 273 ∨ ¬ v 21 ∨ v 272 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 81 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  exact u6x6 (d9900 v h) b81 (neg2 b77) b273 b272 b53 b274

theorem d11921 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 16 ∨ v 268 ∨ ¬ v 21 ∨ v 267 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 81 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b269 : ¬ v 269 := u2x0 h.g14.c1263 b48
  exact u6x6 (d9896 v h) b81 (neg2 b76) b268 b267 b45 b269

theorem d11922 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b92 : ¬ v 92 := u5x0 (d11903 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b33 : ¬ v 33 := u5x0 (d11912 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b24 : ¬ v 24 := u5x0 (d11915 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b95 : ¬ v 95 := u5x0 (d11919 v h) (neg2 b17) b377 b10 (neg2 b59)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b41 : ¬ v 41 := u9x0 (d11921 v h) (neg2 b16) b268 (neg2 b21) b267 (neg2 b3) (neg2 b17) b81 (neg2 b76)
  exact u2x2 h.g29.c2582 (neg2 b513) b41

theorem d11923 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 347 ∨ v 612 ∨ ¬ v 335 ∨ v 89 ∨ ¬ v 21 ∨ ¬ v 102 ∨ v 548 ∨ v 576 ∨ v 444 ∨ v 575 ∨ v 547 ∨ v 319 ∨ v 443 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b445 : v 445 := u5x2 (d10349 v h) b24 (neg2 b365) b443 b444
  have b19 : ¬ v 19 := u4x0 h.g4.c351 (neg2 b21) (neg2 b35) (neg2 b37)
  have b287 : ¬ v 287 := u9x0 (d10629 v h) b576 b575 b550 b578 b19 (neg2 b75) b548 b547
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d11924 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 24 ∨ ¬ v 347 ∨ v 508 ∨ v 507 ∨ ¬ v 53 ∨ v 204 ∨ ¬ v 335 ∨ ¬ v 21 ∨ v 202 ∨ v 576 ∨ v 575 ∨ v 79 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b35 : v 35 := u3x2 h.g39.c3455 (neg2 b614) (neg2 b335)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b19 : ¬ v 19 := u4x0 h.g4.c351 (neg2 b21) (neg2 b35) (neg2 b37)
  have b51 : ¬ v 51 := u4x2 h.g6.c547 (neg2 b35) (neg2 b37) (neg2 b53)
  have b40 : ¬ v 40 := u4x3 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b509 : v 509 := u5x2 (d10123 v h) b40 (neg2 b365) b508 b507
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  exact u4x4 h.g6.c556 (neg2 b37) (neg2 b39) (neg2 b53) (neg2 b55)

theorem d11925 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 53 ∨ v 204 ∨ ¬ v 335 ∨ v 89 ∨ v 616 ∨ v 588 ∨ v 587 ∨ v 513 ∨ v 615 ∨ ¬ v 21 ∨ ¬ v 102 ∨ v 202 ∨ v 548 ∨ v 576 ∨ v 444 ∨ v 575 ∨ v 547 ∨ v 319 ∨ v 313 ∨ v 443 ∨ v 79 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b318 : ¬ v 318 := u2x0 h.g18.c1607 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b347 : v 347 := u2x1 h.g29.c2583 (neg2 b514)
  have b24 : v 24 := u15x0 (d11923 v h) (neg2 b347) b612 (neg2 b335) b89 (neg2 b21) (neg2 b102) b548 b576 b444 b575 b547 b319 b443 (neg2 b59)
  have b614 : ¬ v 614 := u14x0 (d11924 v h) (neg2 b24) (neg2 b347) b508 b507 (neg2 b53) b204 (neg2 b335) (neg2 b21) b202 b576 b575 b79 (neg2 b59)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b321 : v 321 := u5x4 (d10056 v h) b89 (neg2 b317) b318 b319
  have b96 : v 96 := u2x1 h.g18.c1636 (neg2 b321)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b45 : v 45 := u5x0 (d10225 v h) (neg2 b347) (neg2 b96) b587 b588
  have b48 : ¬ v 48 := u4x3 h.g4.c389 (neg2 b21) (neg2 b24) (neg2 b45)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b43) (neg2 b45)
  have b365 : ¬ v 365 := u5x1 (d10229 v h) b48 (neg2 b96) b587 b588
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  exact u5x5 (d10049 v h) b89 b316 b312 b313 (neg2 b311)

theorem d11926 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 335 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 102 ∨ v 337 ∨ v 339 ∨ v 336 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b49) (neg2 b51)
  have b35 : ¬ v 35 := u4x1 h.g6.c534 (neg2 b33) (neg2 b49) (neg2 b51)
  have b340 : v 340 := u7x2 (d10081 v h) b6 (neg2 b85) b337 (neg2 b335) b339 b336
  exact u3x3 h.g20.c1793 (neg2 b340) (neg2 b102) b35

theorem d11927 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 272 ∨ ¬ v 16 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 21 ∨ v 95 ∨ v 17 ∨ v 361 ∨ v 319 ∨ v 313 ∨ v 337 ∨ v 443 ∨ v 81 ∨ v 79 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b548 : ¬ v 548 := u3x0 h.g32.c2761 (neg2 b59) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b547 : ¬ v 547 := u2x0 (d8422 v h) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b615 : ¬ v 615 := u2x0 (d8442 v h) b41
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b587 : ¬ v 587 := u2x0 (d8460 v h) b41
  have b588 : ¬ v 588 := u3x0 h.g36.c3181 (neg2 b59) b41
  have b616 : ¬ v 616 := u3x0 h.g39.c3478 (neg2 b59) b41
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b204 : ¬ v 204 := u2x0 h.g11.c1001 b56
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  have b53 : v 53 := u6x4 (d9900 v h) b81 (neg2 b77) b273 b272 b274
  have b33 : v 33 := u23x0 (d11925 v h) (neg2 b53) b204 (neg2 b335) b89 b616 b588 b587 b513 b615 (neg2 b21) (neg2 b102) b202 b548 b576 b444 b575 b547 b319 b313 b443 b79 (neg2 b59)
  have b51 : ¬ v 51 := u10x0 (d11926 v h) (neg2 b33) (neg2 b49) (neg2 b335) (neg2 b3) (neg2 b85) (neg2 b102) b337 b339 b336
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b39 : ¬ v 39 := u4x1 h.g6.c538 (neg2 b33) (neg2 b49) (neg2 b55)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b49) (neg2 b55)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d11928 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 41 ∨ v 272 ∨ ¬ v 16 ∨ ¬ v 3 ∨ v 273 ∨ v 81 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g6.c564 (neg2 b41) (neg2 b45) (neg2 b49)
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  exact u6x6 (d9900 v h) b81 (neg2 b77) b273 b272 b53 b274

theorem d11930 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 445 ∨ ¬ v 33 ∨ ¬ v 45 ∨ ¬ v 41 ∨ ¬ v 137 ∨ ¬ v 21 ∨ ¬ v 102 ∨ v 576 ∨ v 575 ∨ v 361 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g4.c388 (neg2 b21) (neg2 b45) (neg2 b47)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b41) (neg2 b47)
  have b39 : ¬ v 39 := u4x1 h.g6.c510 (neg2 b33) (neg2 b41) (neg2 b47)
  have b311 : ¬ v 311 := u3x1 h.g26.c2314 (neg2 b445) b23
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d11931 (v : Nat → Prop) (h : Inputs v) : v 340 ∨ ¬ v 33 ∨ v 90 ∨ ¬ v 45 ∨ v 199 ∨ ¬ v 41 ∨ ¬ v 137 ∨ ¬ v 21 ∨ ¬ v 102 ∨ v 197 ∨ v 576 ∨ v 444 ∨ v 575 ∨ v 361 ∨ v 337 ∨ v 289 ∨ v 443 ∨ v 79 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b340 : ¬ v 340 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b335 : ¬ v 335 := u6x3 (d10077 v h) b90 b340 b337 b339 b336
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b47 : ¬ v 47 := u12x0 (d11930 v h) (neg2 b445) (neg2 b33) (neg2 b45) (neg2 b41) (neg2 b137) (neg2 b21) (neg2 b102) b576 b575 b361 (neg2 b59)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b43 : v 43 := u6x5 (d9848 v h) b79 (neg2 b76) b198 b199 b197
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b41) (neg2 b43)
  have b35 : ¬ v 35 := u4x1 h.g6.c506 (neg2 b33) (neg2 b41) (neg2 b43)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b43) (neg2 b45)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d11932 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 287 ∨ v 90 ∨ v 619 ∨ ¬ v 45 ∨ v 199 ∨ ¬ v 41 ∨ ¬ v 137 ∨ ¬ v 21 ∨ v 243 ∨ v 197 ∨ v 576 ∨ v 444 ∨ v 575 ∨ v 361 ∨ v 443 ∨ v 79 ∨ ¬ v 61 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b340 : v 340 := u20x0 (d11931 v h) (neg2 b33) b90 (neg2 b45) b199 (neg2 b41) (neg2 b137) (neg2 b21) (neg2 b102) b197 b576 b444 b575 b361 b337 b289 b443 b79 b339 (neg2 b59)
  have b104 : v 104 := u2x1 h.g20.c1788 (neg2 b340)
  have b35 : v 35 := u3x2 h.g20.c1793 (neg2 b340) (neg2 b102)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b51 : v 51 := u5x0 (d8959 v h) b619 (neg2 b104) (neg2 b61) (neg2 b287)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b43 : ¬ v 43 := u4x3 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b51) (neg2 b53)
  have b103 : ¬ v 103 := u3x1 h.g20.c1794 (neg2 b340) b43
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  exact u7x7 (d10025 v h) b6 (neg2 b85) b292 b291 b289 b288 (neg2 b287)

theorem d11933 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 35 ∨ ¬ v 299 ∨ ¬ v 287 ∨ v 619 ∨ ¬ v 45 ∨ ¬ v 85 ∨ v 243 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b51 : v 51 := u5x0 (d8959 v h) b619 (neg2 b104) (neg2 b61) (neg2 b287)
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b43 : ¬ v 43 := u4x0 h.g6.c575 (neg2 b45) (neg2 b51) (neg2 b53)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b303 : v 303 := u7x5 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b304
  exact u2x2 h.g17.c1499 (neg2 b303) b96

theorem d11934 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 299 ∨ ¬ v 287 ∨ v 90 ∨ v 619 ∨ ¬ v 45 ∨ ¬ v 85 ∨ ¬ v 21 ∨ v 243 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b104 : ¬ v 104 := u11x0 (d11933 v h) (neg2 b35) (neg2 b299) (neg2 b287) b619 (neg2 b45) (neg2 b85) b243 b377 b10 (neg2 b59)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b37 : ¬ v 37 := u4x3 h.g4.c351 (neg2 b19) (neg2 b21) (neg2 b35)
  have b43 : ¬ v 43 := u4x2 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b45)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b303 : v 303 := u7x5 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b304
  exact u2x2 h.g17.c1499 (neg2 b303) b96

theorem d11935 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 137 ∨ ¬ v 21 ∨ v 95 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b41 : v 41 := u17x0 (d11927 v h) b272 (neg2 b16) (neg2 b3) (neg2 b85) (neg2 b21) b95 b17 b361 b319 b313 b337 b443 b81 b79 b339 (neg2 b59)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b199 : ¬ v 199 := u2x0 h.g11.c987 b48
  have b269 : ¬ v 269 := u2x0 h.g14.c1263 b48
  have b45 : v 45 := u6x4 (d9896 v h) b81 (neg2 b76) b268 b267 b269
  have b49 : ¬ v 49 := u9x0 (d11928 v h) (neg2 b45) (neg2 b41) b272 (neg2 b16) (neg2 b3) b273 b81 (neg2 b77)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b33 : ¬ v 33 := u20x0 (d11932 v h) (neg2 b287) b90 b619 (neg2 b45) b199 (neg2 b41) (neg2 b137) (neg2 b21) b243 b197 b576 b444 b575 b361 b443 b79 (neg2 b61) b339 (neg2 b59)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b35 : ¬ v 35 := u12x0 (d11934 v h) (neg2 b299) (neg2 b287) b90 b619 (neg2 b45) (neg2 b85) (neg2 b21) b243 b377 b10 (neg2 b59)
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d11936 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 45 ∨ v 90 ∨ ¬ v 33 ∨ ¬ v 16 ∨ ¬ v 137 ∨ ¬ v 21 ∨ v 243 ∨ v 17 ∨ v 361 ∨ v 443 ∨ v 79 ∨ ¬ v 61 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b199 : v 199 := u20x5 (d11932 v h) (neg2 b33) (neg2 b287) b90 b619 (neg2 b45) (neg2 b41) (neg2 b137) (neg2 b21) b243 b197 b576 b444 b575 b361 b443 b79 (neg2 b61) b339 (neg2 b59)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  exact u2x2 h.g11.c987 (neg2 b199) b48

theorem d11939 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 88 ∨ ¬ v 102 ∨ v 576 ∨ v 575 ∨ v 361 ∨ v 313 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u11x11 (d6337 v h) (neg2 b88) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312 b575

theorem d11940 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 39 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 16 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 169 ∨ ¬ v 102 ∨ v 17 ∨ v 337 ∨ v 289 ∨ v 443 ∨ v 79 ∨ v 78 ∨ v 58 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b204 : ¬ v 204 := u2x0 h.g11.c1001 b56
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b49) (neg2 b51)
  have b35 : ¬ v 35 := u4x1 h.g6.c534 (neg2 b33) (neg2 b49) (neg2 b51)
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b22 : ¬ v 22 := u4x1 h.g4.c408 (neg2 b19) (neg2 b51) (neg2 b54)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  exact u2x2 h.g7.c663 (neg2 b112) b22

theorem d11941 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 21 ∨ v 95 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b88 : v 88 := u7x0 (d11935 v h) (neg2 b137) (neg2 b21) b95 b377 b10 (neg2 b59)
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b39 : v 39 := u8x0 (d11939 v h) (neg2 b88) (neg2 b102) b576 b575 b361 b313 (neg2 b59)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b49 : ¬ v 49 := u17x0 (d11940 v h) (neg2 b39) (neg2 b34) (neg2 b33) (neg2 b16) (neg2 b3) (neg2 b85) b169 (neg2 b102) b17 b337 b289 b443 b79 b78 b58 (neg2 b59)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b45 : ¬ v 45 := u15x1 (d11936 v h) b49 b90 (neg2 b33) (neg2 b16) (neg2 b137) (neg2 b21) b243 b17 b361 b443 b79 (neg2 b61) b339 (neg2 b59)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b291 : v 291 := u5x1 (d10698 v h) (neg2 b61) b89 b292 (neg2 b287)
  have b364 : v 364 := u10x2 (d6587 v h) (neg2 b84) b316 b313 b361 b13 b575 b576 (neg2 b61) (neg2 b93)
  have b19 : v 19 := u3x2 h.g16.c1412 (neg2 b291) (neg2 b93)
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b51 : v 51 := u5x0 (d8959 v h) b619 (neg2 b104) (neg2 b61) (neg2 b287)
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b51) (neg2 b53)

theorem d11942 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 88 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 102 ∨ v 444 ∨ v 337 ∨ v 289 ∨ v 443 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b291 : v 291 := u11x3 (d6238 v h) (neg2 b88) (neg2 b102) b339 b289 b337 b443 b35 b336 b288 b444
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  exact u2x2 h.g16.c1409 (neg2 b291) b96

theorem d11943 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 39 ∨ ¬ v 88 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 6 ∨ v 164 ∨ ¬ v 102 ∨ v 17 ∨ v 283 ∨ v 337 ∨ v 289 ∨ v 443 ∨ v 78 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b163 : ¬ v 163 := u2x0 h.g9.c846 b47
  have b3 : ¬ v 3 := u12x0 (d11942 v h) (neg2 b41) (neg2 b88) (neg2 b33) (neg2 b6) (neg2 b102) b444 b337 b289 b443 b339 (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b417 : v 417 := u4x3 (d9729 v h) (neg2 b59) b3 b418
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  have b34 : ¬ v 34 := u4x1 h.g6.c505 (neg2 b33) (neg2 b41) (neg2 b42)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b285 : v 285 := u7x6 (d10020 v h) (neg2 b88) b34 (neg2 b281) b286 b283 b282
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b4 : v 4 := u3x2 h.g15.c1366 (neg2 b285) (neg2 b92)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d11944 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 168 ∨ ¬ v 49 ∨ ¬ v 88 ∨ ¬ v 33 ∨ v 137 ∨ v 169 ∨ ¬ v 102 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b50 : v 50 := u6x5 (d9828 v h) b78 (neg2 b77) b168 b169 b167
  have b34 : ¬ v 34 := u4x1 h.g6.c533 (neg2 b33) (neg2 b49) (neg2 b50)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b329 : ¬ v 329 := u7x4 (d10076 v h) (neg2 b88) b34 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b413 : v 413 := u4x3 (d10474 v h) (neg2 b59) b3 b414
  have b417 : v 417 := u4x3 (d9729 v h) (neg2 b59) b3 b418
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b285 : v 285 := u7x6 (d10020 v h) (neg2 b88) b34 (neg2 b281) b286 b283 b282
  have b42 : ¬ v 42 := u4x1 h.g6.c561 (neg2 b41) (neg2 b49) (neg2 b50)
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  exact u3x3 h.g9.c772 (neg2 b138) (neg2 b96) b42

theorem d11945 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 33 ∨ v 137 ∨ v 169 ∨ v 164 ∨ ¬ v 102 ∨ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b39 : v 39 := u8x0 (d11939 v h) (neg2 b88) (neg2 b102) b576 b575 b361 b313 (neg2 b59)
  have b49 : v 49 := u16x0 (d11943 v h) (neg2 b39) (neg2 b88) (neg2 b33) (neg2 b92) (neg2 b6) b164 (neg2 b102) b17 b283 b337 b289 b443 b78 b339 (neg2 b59)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b3 : v 3 := u10x0 (d11944 v h) b168 (neg2 b49) (neg2 b88) (neg2 b33) b137 b169 (neg2 b102) b377 (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b41 : ¬ v 41 := u12x1 (d11942 v h) (neg2 b3) (neg2 b88) (neg2 b33) (neg2 b6) (neg2 b102) b444 b337 b289 b443 b339 (neg2 b59)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b335 : ¬ v 335 := u7x4 (d10083 v h) b35 (neg2 b88) b340 b337 b339 b336
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  exact u4x4 (d9743 v h) (neg2 b59) b449 b450 b17

theorem d11946 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 39 ∨ ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 202 ∨ v 79 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b204 : v 204 := u6x3 (d9852 v h) b79 (neg2 b77) b203 b202 b51
  exact u2x2 h.g11.c1001 (neg2 b204) b56

theorem d11947 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 194 ∨ v 17 ∨ v 79 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b49 : ¬ v 49 := u9x0 (d11946 v h) (neg2 b39) (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b6) b202 b79 (neg2 b77)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b199 : v 199 := u6x3 (d9848 v h) b79 (neg2 b76) b198 b197 b43
  exact u2x2 h.g11.c987 (neg2 b199) b48

theorem d11948 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 287 ∨ ¬ v 41 ∨ v 90 ∨ v 3 ∨ ¬ v 16 ∨ v 267 ∨ ¬ v 33 ∨ v 333 ∨ ¬ v 92 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 21 ∨ v 164 ∨ v 268 ∨ v 243 ∨ v 197 ∨ ¬ v 84 ∨ v 604 ∨ v 603 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b163 : ¬ v 163 := u2x0 h.g9.c846 b47
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  have b34 : ¬ v 34 := u4x1 h.g6.c505 (neg2 b33) (neg2 b41) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b48 : v 48 := u2x1 h.g14.c1263 (neg2 b269)
  have b24 : ¬ v 24 := u4x1 h.g4.c377 (neg2 b18) (neg2 b42) (neg2 b48)
  have b43 : ¬ v 43 := u4x2 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g3.c265 (neg2 b16) (neg2 b42) (neg2 b48)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b199 : v 199 := u6x3 (d9848 v h) b79 (neg2 b76) b198 b197 b43
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b100 : v 100 := u2x1 h.g11.c985 (neg2 b199)
  have b2 : v 2 := u9x0 (d11859 v h) b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b5 : v 5 := u7x0 (d10023 v h) (neg2 b84) b292 b291 b289 b288 (neg2 b287)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  exact u6x6 (d10261 v h) b19 (neg2 b287) (neg2 b100) b604 b603 b606

theorem d11949 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 16 ∨ v 267 ∨ ¬ v 33 ∨ v 333 ∨ ¬ v 92 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 21 ∨ v 164 ∨ v 268 ∨ v 243 ∨ v 17 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b3 : ¬ v 3 := u8x0 (d11947 v h) (neg2 b16) (neg2 b33) (neg2 b6) b194 b17 b79 (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b417 : v 417 := u4x3 (d9729 v h) (neg2 b59) b3 b418
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b47 : v 47 := u22x0 (d11948 v h) (neg2 b287) (neg2 b41) b90 b3 (neg2 b16) b267 (neg2 b33) b333 (neg2 b92) (neg2 b6) (neg2 b18) (neg2 b21) b164 b268 b243 b197 (neg2 b84) b604 b603 b377 (neg2 b59)
  have b39 : ¬ v 39 := u4x1 h.g6.c510 (neg2 b33) (neg2 b41) (neg2 b47)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  exact u6x6 (d10197 v h) (neg2 b281) b4 b574 b572 b571 (neg2 b92)

theorem d11950 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 55 ∨ ¬ v 34 ∨ ¬ v 49 ∨ v 162 ∨ ¬ v 33 ∨ v 164 ∨ v 78 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g6.c566 (neg2 b41) (neg2 b49) (neg2 b55)
  have b163 : v 163 := u6x2 (d9824 v h) b78 (neg2 b76) b162 b42 b164
  exact u2x2 h.g9.c846 (neg2 b163) b47

theorem d11951 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 49 ∨ v 167 ∨ v 162 ∨ v 157 ∨ ¬ v 33 ∨ ¬ v 18 ∨ v 169 ∨ v 164 ∨ ¬ v 102 ∨ v 17 ∨ v 313 ∨ v 79 ∨ v 78 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  have b55 : v 55 := u2x1 h.g10.c860 (neg2 b168)
  have b41 : ¬ v 41 := u9x0 (d11950 v h) (neg2 b55) (neg2 b34) (neg2 b49) b162 (neg2 b33) b164 b78 (neg2 b76)
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

theorem d11952 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 21 ∨ v 95 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b137 : ¬ v 137 := u6x0 (d11941 v h) (neg2 b21) b95 b377 b10 (neg2 b59)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b88 : ¬ v 88 := u10x0 (d11945 v h) (neg2 b33) b137 b169 b164 (neg2 b102) b17 b377 b339 (neg2 b59)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b3 : ¬ v 3 := u8x0 (d11947 v h) (neg2 b16) (neg2 b33) (neg2 b6) b194 b17 b79 (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b49 : v 49 := u15x0 (d11949 v h) (neg2 b16) b267 (neg2 b33) b333 (neg2 b92) (neg2 b6) (neg2 b18) (neg2 b21) b164 b268 b243 b17 b377 (neg2 b59)
  have b39 : v 39 := u15x0 (d11951 v h) (neg2 b49) b167 b162 b157 (neg2 b33) (neg2 b18) b169 b164 (neg2 b102) b17 b313 b79 b78 (neg2 b59)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b50 : v 50 := u6x5 (d9828 v h) b78 (neg2 b77) b168 b169 b167
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g6.c533 (neg2 b33) (neg2 b49) (neg2 b50)
  have b274 : v 274 := u6x5 (d9900 v h) b81 (neg2 b77) b273 b272 b53
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b56 : v 56 := u2x1 h.g14.c1277 (neg2 b274)
  have b4 : ¬ v 4 := u4x0 h.g3.c293 (neg2 b16) (neg2 b50) (neg2 b56)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b2 : v 2 := u9x0 (d11859 v h) b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b15 : ¬ v 15 := u4x1 h.g1.c153 (neg2 b2) (neg2 b50) (neg2 b56)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d11953 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 34 ∨ ¬ v 49 ∨ ¬ v 16 ∨ v 272 ∨ v 612 ∨ v 333 ∨ ¬ v 92 ∨ ¬ v 18 ∨ ¬ v 21 ∨ v 95 ∨ ¬ v 84 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  have b274 : v 274 := u6x5 (d9900 v h) b81 (neg2 b77) b273 b272 b53
  have b56 : v 56 := u2x1 h.g14.c1277 (neg2 b274)
  have b3 : ¬ v 3 := u4x0 h.g3.c287 (neg2 b16) (neg2 b49) (neg2 b56)
  have b4 : ¬ v 4 := u4x0 h.g3.c293 (neg2 b16) (neg2 b50) (neg2 b56)
  have b24 : ¬ v 24 := u4x1 h.g4.c405 (neg2 b18) (neg2 b50) (neg2 b56)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b15 : v 15 := u7x1 (d11889 v h) b24 (neg2 b84) b612 (neg2 b102) b377 (neg2 b59)
  have b2 : v 2 := u9x0 (d11859 v h) b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)
  exact u4x4 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50) (neg2 b56)

theorem d11954 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 50 ∨ ¬ v 49 ∨ ¬ v 16 ∨ ¬ v 6 ∨ v 169 ∨ v 202 ∨ ¬ v 69 ∨ v 79 ∨ v 78 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b85 : v 85 := u2x1 h.g9.c855 (neg2 b167)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b204 : v 204 := u6x3 (d9852 v h) b79 (neg2 b77) b203 b202 b51
  exact u2x2 h.g11.c1001 (neg2 b204) b56

theorem d11955 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 49 ∨ ¬ v 16 ∨ v 272 ∨ v 267 ∨ ¬ v 21 ∨ v 95 ∨ v 17 ∨ v 361 ∨ v 319 ∨ v 313 ∨ v 337 ∨ v 443 ∨ v 81 ∨ v 79 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b41 : v 41 := u17x0 (d11927 v h) b272 (neg2 b16) (neg2 b3) (neg2 b85) (neg2 b21) b95 b17 b361 b319 b313 b337 b443 b81 b79 b339 (neg2 b59)
  have b45 : ¬ v 45 := u9x1 (d11928 v h) (neg2 b49) (neg2 b41) b272 (neg2 b16) (neg2 b3) b273 b81 (neg2 b77)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  exact u2x2 h.g14.c1263 (neg2 b269) b48

theorem d11956 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 39 ∨ ¬ v 55 ∨ v 33 ∨ v 303 ∨ v 351 ∨ ¬ v 18 ∨ ¬ v 21 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 84 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b37 : ¬ v 37 := u4x0 h.g6.c556 (neg2 b39) (neg2 b53) (neg2 b55)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b9 : v 9 := u9x0 (d11857 v h) b304 b352 b33 b303 b351 (neg2 b84) b377 (neg2 b59)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g2.c164 (neg2 b9) (neg2 b53) (neg2 b55)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d11957 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 55 ∨ v 34 ∨ ¬ v 49 ∨ ¬ v 16 ∨ v 272 ∨ v 33 ∨ v 303 ∨ v 351 ∨ ¬ v 18 ∨ ¬ v 21 ∨ v 144 ∨ ¬ v 102 ∨ v 273 ∨ ¬ v 84 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b53 : ¬ v 53 := u13x0 (d11956 v h) (neg2 b39) (neg2 b55) b33 b303 b351 (neg2 b18) (neg2 b21) b144 (neg2 b102) (neg2 b84) b377 (neg2 b59)
  have b274 : v 274 := u6x5 (d9900 v h) b81 (neg2 b77) b273 b272 b53
  have b56 : v 56 := u2x1 h.g14.c1277 (neg2 b274)
  have b3 : ¬ v 3 := u4x0 h.g3.c287 (neg2 b16) (neg2 b49) (neg2 b56)
  have b40 : ¬ v 40 := u4x1 h.g6.c560 (neg2 b39) (neg2 b55) (neg2 b56)
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x2 (d10474 v h) (neg2 b59) b3 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u3x3 h.g29.c2567 (neg2 b509) (neg2 b317) b40

theorem d11958 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 157 ∨ ¬ v 49 ∨ ¬ v 16 ∨ v 33 ∨ v 303 ∨ v 351 ∨ v 333 ∨ ¬ v 92 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 21 ∨ v 169 ∨ v 144 ∨ v 95 ∨ v 202 ∨ ¬ v 69 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b50 : ¬ v 50 := u14x0 (d11953 v h) b34 (neg2 b49) (neg2 b16) b272 b612 b333 (neg2 b92) (neg2 b18) (neg2 b21) b95 (neg2 b84) b377 (neg2 b59)
  have b55 : v 55 := u11x0 (d11954 v h) b50 (neg2 b49) (neg2 b16) (neg2 b6) b169 b202 (neg2 b69) b79 b78 (neg2 b77)
  have b39 : ¬ v 39 := u17x0 (d11957 v h) (neg2 b55) b34 (neg2 b49) (neg2 b16) b272 b33 b303 b351 (neg2 b18) (neg2 b21) b144 (neg2 b102) b273 (neg2 b84) b377 (neg2 b59)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d11959 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 16 ∨ v 33 ∨ v 303 ∨ v 351 ∨ ¬ v 138 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 21 ∨ v 169 ∨ v 144 ∨ v 95 ∨ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b85 : ¬ v 85 := u17x0 (d11955 v h) (neg2 b49) (neg2 b16) b272 b267 (neg2 b21) b95 b17 b361 b319 b313 b337 b443 b81 b79 b339 (neg2 b59)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b34 : v 34 := u19x0 (d11958 v h) b157 (neg2 b49) (neg2 b16) b33 b303 b351 b333 (neg2 b92) (neg2 b6) (neg2 b18) (neg2 b21) b169 b144 b95 b202 (neg2 b69) b377 (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b9 : v 9 := u9x0 (d11857 v h) b304 b352 b33 b303 b351 (neg2 b84) b377 (neg2 b59)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b100 : ¬ v 100 := u2x1 h.g7.c668 (neg2 b114)
  have b334 : ¬ v 334 := u3x0 h.g19.c1744 (neg2 b98) b2
  have b286 : ¬ v 286 := u3x0 h.g15.c1372 (neg2 b98) b2
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b3 : v 3 := u9x4 (d11859 v h) b2 b334 b286 b285 b333 (neg2 b84) b377 (neg2 b59)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b49)
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b53 : v 53 := u6x4 (d9900 v h) b81 (neg2 b77) b273 b272 b274
  exact u4x4 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53) (neg2 b55)

theorem d11960 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 55 ∨ ¬ v 299 ∨ v 90 ∨ v 592 ∨ v 591 ∨ v 33 ∨ v 303 ∨ v 351 ∨ ¬ v 18 ∨ ¬ v 21 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 84 ∨ v 377 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b9 : v 9 := u9x0 (d11857 v h) b304 b352 b33 b303 b351 (neg2 b84) b377 (neg2 b59)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b53 : v 53 := u5x1 (d10237 v h) (neg2 b299) (neg2 b97) b592 b591
  exact u4x4 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53) (neg2 b55)

theorem d11961 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 21 ∨ v 95 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u6x0 (d11952 v h) (neg2 b21) b95 b377 b10 (neg2 b59)
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b137 : ¬ v 137 := u6x0 (d11941 v h) (neg2 b21) b95 b377 b10 (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b49 : ¬ v 49 := u16x0 (d11959 v h) (neg2 b16) b33 b303 b351 (neg2 b138) (neg2 b6) (neg2 b18) (neg2 b21) b169 b144 b95 b17 b377 b339 (neg2 b59)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b34 : ¬ v 34 := u4x2 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b37)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b3 : v 3 := u4x1 (d10474 v h) (neg2 b59) b414 b413
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b199 : ¬ v 199 := u2x0 h.g11.c987 b48
  have b269 : ¬ v 269 := u2x0 h.g14.c1263 b48
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b45 : v 45 := u6x4 (d9896 v h) b81 (neg2 b76) b268 b267 b269
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b39 : ¬ v 39 := u4x1 h.g6.c528 (neg2 b37) (neg2 b45) (neg2 b47)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  exact u12x12 (d11934 v h) (neg2 b35) (neg2 b299) (neg2 b287) b90 b619 (neg2 b45) (neg2 b85) (neg2 b21) b243 b377 b10 (neg2 b59)

theorem d11962 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 95 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b366 : ¬ v 366 := u2x0 h.g22.c1979 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b137 : ¬ v 137 := u6x0 (d11941 v h) (neg2 b21) b95 b377 b10 (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b33 : ¬ v 33 := u6x0 (d11952 v h) (neg2 b21) b95 b377 b10 (neg2 b59)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b49 : ¬ v 49 := u16x0 (d11959 v h) (neg2 b16) b33 b303 b351 (neg2 b138) (neg2 b6) (neg2 b18) (neg2 b21) b169 b144 b95 b17 b377 b339 (neg2 b59)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b591 : ¬ v 591 := u2x0 (d8452 v h) b49
  have b592 : ¬ v 592 := u3x0 h.g36.c3223 (neg2 b59) b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b37 : ¬ v 37 := u6x0 (d11961 v h) (neg2 b21) b95 b377 b10 (neg2 b59)
  have b85 : ¬ v 85 := u7x1 (d11877 v h) b37 b33 (neg2 b92) b377 b10 (neg2 b59)
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b55 : ¬ v 55 := u16x1 (d11960 v h) b37 (neg2 b299) b90 b592 b591 b33 b303 b351 (neg2 b18) (neg2 b21) b144 (neg2 b102) (neg2 b84) b377 (neg2 b59)
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b50 : v 50 := u6x5 (d9828 v h) b78 (neg2 b77) b168 b169 b167
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b53 : ¬ v 53 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50)
  exact u5x5 (d10237 v h) (neg2 b299) b53 (neg2 b97) b592 b591

theorem d11965 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 24 ∨ ¬ v 16 ∨ v 184 ∨ v 21 ∨ v 182 ∨ v 576 ∨ v 444 ∨ v 575 ∨ v 443 ∨ v 79 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b19 : v 19 := u6x0 (d10203 v h) (neg2 b287) b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b6 : ¬ v 6 := u4x0 h.g2.c186 (neg2 b16) (neg2 b19) (neg2 b24)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u4x0 h.g2.c196 (neg2 b16) (neg2 b23) (neg2 b24)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d11966 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 95 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b21 : ¬ v 21 := u5x0 (d11962 v h) b95 b377 b10 (neg2 b59)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b347 : ¬ v 347 := u12x0 (d11965 v h) (neg2 b24) (neg2 b16) b184 b21 b182 b576 b444 b575 b443 b79 (neg2 b59)
  have b509 : v 509 := u4x2 (d11740 v h) b33 b347 (neg2 b59)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b19 : v 19 := u3x2 h.g35.c3076 (neg2 b578) (neg2 b335)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b6 : ¬ v 6 := u4x0 h.g2.c186 (neg2 b16) (neg2 b19) (neg2 b24)
  have b14 : ¬ v 14 := u4x0 h.g2.c196 (neg2 b16) (neg2 b23) (neg2 b24)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d11967 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 51 ∨ v 168 ∨ ¬ v 33 ∨ v 184 ∨ v 169 ∨ v 149 ∨ ¬ v 102 ∨ v 17 ∨ v 361 ∨ v 79 ∨ v 78 ∨ ¬ v 61 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b49 : ¬ v 49 := u4x2 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b51)
  have b19 : ¬ v 19 := u9x7 (d11812 v h) b78 (neg2 b35) b158 b169 b149 (neg2 b51) b168 (neg2 b59)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u6x6 (d10203 v h) b19 (neg2 b287) b576 b578 b575 (neg2 b93)

theorem d11968 (v : Nat → Prop) (h : Inputs v) : v 287 ∨ v 285 ∨ ¬ v 50 ∨ v 333 ∨ v 3 ∨ ¬ v 51 ∨ ¬ v 33 ∨ ¬ v 102 ∨ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : ¬ v 287 := fun z => rejected (Or.inl z)
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b35 : ¬ v 35 := u4x1 h.g6.c534 (neg2 b33) (neg2 b49) (neg2 b51)
  have b34 : ¬ v 34 := u4x1 h.g6.c533 (neg2 b33) (neg2 b49) (neg2 b50)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b5 : v 5 := u7x0 (d10079 v h) (neg2 b84) b340 b337 (neg2 b335) b339 b336
  have b2 : v 2 := u9x0 (d11859 v h) b334 b286 b285 b3 b333 (neg2 b84) b377 (neg2 b59)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d11969 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 41 ∨ v 167 ∨ v 162 ∨ v 157 ∨ ¬ v 51 ∨ ¬ v 18 ∨ ¬ v 33 ∨ v 199 ∨ v 169 ∨ v 164 ∨ ¬ v 102 ∨ v 17 ∨ v 313 ∨ v 79 ∨ v 78 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b39 : v 39 := u15x0 (d11951 v h) (neg2 b49) b167 b162 b157 (neg2 b33) (neg2 b18) b169 b164 (neg2 b102) b17 b313 b79 b78 (neg2 b59)
  have b43 : ¬ v 43 := u4x1 h.g6.c562 (neg2 b41) (neg2 b49) (neg2 b51)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d11970 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 6 ∨ ¬ v 51 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 33 ∨ v 199 ∨ v 169 ∨ v 164 ∨ ¬ v 102 ∨ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b50 : v 50 := u6x5 (d9828 v h) b78 (neg2 b77) b168 b169 b167
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b50) (neg2 b51)
  have b4 : ¬ v 4 := u4x0 h.g3.c288 (neg2 b6) (neg2 b50) (neg2 b51)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b287 : v 287 := u12x0 (d11968 v h) b285 (neg2 b50) b333 b3 (neg2 b51) (neg2 b33) (neg2 b102) b17 b377 b339 (neg2 b59)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b335 : ¬ v 335 := u3x1 h.g35.c3076 (neg2 b578) b19
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b49 : ¬ v 49 := u17x0 (d11969 v h) (neg2 b41) b167 b162 b157 (neg2 b51) (neg2 b18) (neg2 b33) b199 b169 b164 (neg2 b102) b17 b313 b79 b78 (neg2 b59)
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b364 : v 364 := u5x1 (d10105 v h) b90 (neg2 b359) b361 b360
  have b39 : v 39 := u3x2 h.g22.c1975 (neg2 b364) (neg2 b102)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b163 : ¬ v 163 := u2x0 h.g9.c846 b47
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  have b43 : v 43 := u6x5 (d9848 v h) b79 (neg2 b76) b198 b199 b197
  exact u4x4 h.g6.c568 (neg2 b42) (neg2 b43) (neg2 b50) (neg2 b51)

theorem d11971 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 33 ∨ v 169 ∨ v 164 ∨ ¬ v 102 ∨ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  exact u10x10 (d11945 v h) (neg2 b88) (neg2 b33) b137 b169 b164 (neg2 b102) b17 b377 b339 (neg2 b59)

theorem d11972 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 4 ∨ ¬ v 92 ∨ v 3 ∨ v 162 ∨ ¬ v 33 ∨ v 199 ∨ v 164 ∨ ¬ v 102 ∨ v 17 ∨ v 361 ∨ v 79 ∨ v 78 ∨ ¬ v 61 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b620 : ¬ v 620 := u3x0 h.g39.c3520 (neg2 b59) b49
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b417 : v 417 := u4x3 (d9729 v h) (neg2 b59) b3 b418
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b574 : v 574 := u6x2 (d10197 v h) (neg2 b281) b4 b572 b571 (neg2 b92)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b364 : v 364 := u5x1 (d10105 v h) b90 (neg2 b359) b361 b360
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b39 : v 39 := u3x2 h.g22.c1975 (neg2 b364) (neg2 b102)
  have b51 : v 51 := u5x0 (d8959 v h) b619 (neg2 b104) (neg2 b61) (neg2 b287)
  have b50 : v 50 := u5x1 (d10291 v h) (neg2 b281) (neg2 b104) b620 b619
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b163 : ¬ v 163 := u2x0 h.g9.c846 b47
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  have b43 : v 43 := u6x5 (d9848 v h) b79 (neg2 b76) b198 b199 b197
  exact u4x4 h.g6.c568 (neg2 b42) (neg2 b43) (neg2 b50) (neg2 b51)

theorem d11973 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 18 ∨ ¬ v 16 ∨ ¬ v 33 ∨ v 204 ∨ v 199 ∨ v 21 ∨ v 169 ∨ v 164 ∨ ¬ v 102 ∨ v 17 ∨ v 377 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b88 : ¬ v 88 := u10x0 (d11945 v h) (neg2 b33) b137 b169 b164 (neg2 b102) b17 b377 b339 (neg2 b59)
  have b3 : ¬ v 3 := u8x0 (d11947 v h) (neg2 b16) (neg2 b33) (neg2 b6) b194 b17 b79 (neg2 b59)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b49 : v 49 := u15x0 (d11972 v h) b4 (neg2 b92) b3 b162 (neg2 b33) b199 b164 (neg2 b102) b17 b361 b79 b78 (neg2 b61) (neg2 b59)
  have b39 : v 39 := u15x0 (d11951 v h) (neg2 b49) b167 b162 b157 (neg2 b33) (neg2 b18) b169 b164 (neg2 b102) b17 b313 b79 b78 (neg2 b59)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  exact u14x14 (d11970 v h) b3 (neg2 b6) (neg2 b51) b168 (neg2 b18) (neg2 b33) b199 b169 b164 (neg2 b102) b17 b377 b339 (neg2 b59)

theorem d11974 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 33 ∨ v 204 ∨ v 184 ∨ v 169 ∨ v 149 ∨ ¬ v 102 ∨ v 273 ∨ v 248 ∨ v 17 ∨ v 361 ∨ v 313 ∨ v 81 ∨ v 79 ∨ v 78 ∨ ¬ v 61 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b6 : ¬ v 6 := u8x3 (d11947 v h) (neg2 b3) (neg2 b16) (neg2 b33) b194 b17 b79 (neg2 b59)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b51 : ¬ v 51 := u14x1 (d11967 v h) b6 b168 (neg2 b33) b184 b169 b149 (neg2 b102) b17 b361 b79 b78 (neg2 b61) (neg2 b59)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b88 : ¬ v 88 := u8x1 (d11939 v h) b39 (neg2 b102) b576 b575 b361 b313 (neg2 b59)
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b13 : v 13 := u10x5 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b575 b576 (neg2 b61) (neg2 b93)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b56 : ¬ v 56 := u4x3 h.g3.c308 (neg2 b14) (neg2 b16) (neg2 b55)
  have b15 : ¬ v 15 := u4x1 h.g0.c28 (neg2 b13) (neg2 b14) (neg2 b16)
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b53 : v 53 := u6x4 (d9900 v h) b81 (neg2 b77) b273 b272 b274
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u4x4 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53) (neg2 b55)

theorem d11975 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b21 : ¬ v 21 := u5x0 (d11962 v h) b95 b377 b10 (neg2 b59)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b33 : v 33 := u5x0 (d11966 v h) b95 b377 b10 (neg2 b59)
  have b252 : ¬ v 252 := u9x0 (d11971 v h) (neg2 b33) b169 b164 (neg2 b102) b17 b377 b339 (neg2 b59)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b3 : ¬ v 3 := u18x0 (d11974 v h) (neg2 b16) (neg2 b33) b204 b184 b169 b149 (neg2 b102) b273 b248 b17 b361 b313 b81 b79 b78 (neg2 b61) (neg2 b59)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  exact u14x14 (d11973 v h) b85 (neg2 b18) (neg2 b16) (neg2 b33) b204 b199 b21 b169 b164 (neg2 b102) b17 b377 b339 (neg2 b59)

theorem d11976 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 99 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b252 : ¬ v 252 := u9x0 (d11971 v h) (neg2 b33) b169 b164 (neg2 b102) b17 b377 b339 (neg2 b59)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b49 : v 49 := u15x0 (d11972 v h) b4 (neg2 b92) b3 b162 (neg2 b33) b199 b164 (neg2 b102) b17 b361 b79 b78 (neg2 b61) (neg2 b59)
  have b39 : v 39 := u15x0 (d11951 v h) (neg2 b49) b167 b162 b157 (neg2 b33) (neg2 b18) b169 b164 (neg2 b102) b17 b313 b79 b78 (neg2 b59)
  have b50 : ¬ v 50 := u4x3 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b49)
  exact u11x11 (d11954 v h) b55 b50 (neg2 b49) (neg2 b16) (neg2 b6) b169 b202 (neg2 b69) b79 b78 (neg2 b77)

theorem d11977 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ ¬ v 3 ∨ v 169 ∨ v 149 ∨ ¬ v 102 ∨ ¬ v 33 ∨ ¬ v 35 ∨ v 17 ∨ v 361 ∨ v 79 ∨ v 78 ∨ ¬ v 61 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b51 : ¬ v 51 := u14x1 (d11967 v h) b6 b168 (neg2 b33) b184 b169 b149 (neg2 b102) b17 b361 b79 b78 (neg2 b61) (neg2 b59)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b49 : ¬ v 49 := u4x2 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b55)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d11978 (v : Nat → Prop) (h : Inputs v) : v 99 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : ¬ v 99 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b78 : ¬ v 78 := u2x1 h.g26.c2277 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b85 : v 85 := u7x0 (d11976 v h) b99 (neg2 b102) (neg2 b33) b377 b10 (neg2 b59)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b100 : v 100 := u13x0 (d11977 v h) (neg2 b3) b169 b149 (neg2 b102) (neg2 b33) (neg2 b35) b17 b361 b79 b78 (neg2 b61) (neg2 b59)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d11979 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 33 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  have b138 : ¬ v 138 := u3x1 (d8967 v h) (neg2 b243) (neg2 b61)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d11980 (v : Nat → Prop) (h : Inputs v) : v 340 ∨ ¬ v 14 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 19 ∨ ¬ v 33 ∨ ¬ v 35 ∨ v 17 ∨ v 337 ∨ v 289 ∨ v 443 ∨ v 79 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b340 : ¬ v 340 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b335 : ¬ v 335 := u7x4 (d10081 v h) b6 (neg2 b85) b340 b337 b339 b336
  have b292 : v 292 := u12x7 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b340 (neg2 b93) (neg2 b85) b6
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b199 : ¬ v 199 := u2x0 h.g11.c986 (neg2 b103)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d11981 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 340 ∨ ¬ v 33 ∨ ¬ v 35 ∨ v 17 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : v 340 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b104 : v 104 := u2x1 h.g20.c1788 (neg2 b340)
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b51 : v 51 := u3x2 h.g16.c1422 (neg2 b292) (neg2 b104)
  have b43 : v 43 := u3x2 h.g20.c1794 (neg2 b340) (neg2 b103)
  have b49 : ¬ v 49 := u4x2 h.g6.c534 (neg2 b33) (neg2 b35) (neg2 b51)
  have b41 : ¬ v 41 := u4x2 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b43)
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b449 : ¬ v 449 := u2x0 h.g26.c2330 b41
  exact u4x4 (d9743 v h) (neg2 b59) b449 b450 b17

theorem d11982 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b99 : ¬ v 99 := u5x0 (d11979 v h) (neg2 b33) b377 b10 (neg2 b59)
  have b102 : ¬ v 102 := u6x1 (d11978 v h) b99 (neg2 b33) b377 b10 (neg2 b59)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d8967 v h) (neg2 b243) (neg2 b61)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b340 : v 340 := u14x0 (d11980 v h) (neg2 b14) (neg2 b3) (neg2 b85) b19 (neg2 b33) (neg2 b35) b17 b337 b289 b443 b79 b339 (neg2 b59)
  have b104 : v 104 := u2x1 h.g20.c1788 (neg2 b340)
  have b239 : ¬ v 239 := u2x0 h.g13.c1138 (neg2 b104)
  have b292 : ¬ v 292 := u6x0 (d11981 v h) (neg2 b340) (neg2 b33) (neg2 b35) b17 (neg2 b59)
  have b287 : ¬ v 287 := u7x6 (d10025 v h) b6 (neg2 b85) b292 b291 b289 b288
  have b449 : ¬ v 449 := u2x0 h.g26.c2328 b287
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b55 : ¬ v 55 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g6.c535 (neg2 b33) (neg2 b36) (neg2 b49)
  have b238 : ¬ v 238 := u2x0 h.g13.c1136 b55
  exact u6x6 (d9876 v h) b80 (neg2 b77) b52 b238 b237 b239

theorem d11983 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 14 ∨ ¬ v 340 ∨ v 19 ∨ ¬ v 3 ∨ v 202 ∨ v 197 ∨ v 576 ∨ ¬ v 69 ∨ v 575 ∨ v 313 ∨ v 79 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b450 : v 450 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b340 : v 340 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b100 : ¬ v 100 := u3x1 h.g20.c1791 (neg2 b340) b19
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b104 : v 104 := u2x1 h.g20.c1788 (neg2 b340)
  have b204 : ¬ v 204 := u2x0 h.g11.c1000 (neg2 b104)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b55 : ¬ v 55 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b49)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b316 : ¬ v 316 := u3x0 h.g18.c1604 (neg2 b104) b55
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  have b89 : v 89 := u5x0 (d10049 v h) b316 b312 b313 (neg2 b311)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : ¬ v 43 := u4x1 h.g6.c562 (neg2 b41) (neg2 b49) (neg2 b51)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d11984 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 292 ∨ ¬ v 340 ∨ v 19 ∨ ¬ v 85 ∨ v 17 ∨ v 313 ∨ v 289 ∨ v 79 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : v 340 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b100 : ¬ v 100 := u3x1 h.g20.c1791 (neg2 b340) b19
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b450 : ¬ v 450 := u13x0 (d11983 v h) (neg2 b14) (neg2 b340) b19 (neg2 b3) b202 b197 b576 (neg2 b69) b575 b313 b79 (neg2 b59)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b6 : v 6 := u7x0 (d10025 v h) (neg2 b85) b292 b291 b289 b288 (neg2 b287)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d11985 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 340 ∨ v 19 ∨ ¬ v 85 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b340 : v 340 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b100 : ¬ v 100 := u3x1 h.g20.c1791 (neg2 b340) b19
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b33 : ¬ v 33 := u4x0 (d11982 v h) b377 b10 (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b354 : ¬ v 354 := u2x0 h.g21.c1887 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b306 : ¬ v 306 := u2x0 h.g17.c1515 (neg2 b59)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b27 : v 27 := u3x2 h.g20.c1792 (neg2 b340) (neg2 b101)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b476 : ¬ v 476 := u3x0 h.g27.c2427 (neg2 b59) b25
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b20 : v 20 := u9x0 (d5984 v h) b475 (neg2 b93) b576 b444 b476 b443 b575 b19
  have b118 : v 118 := u6x5 (d9793 v h) b58 (neg2 b74) b119 b117 b25
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  exact u5x5 (d11868 v h) b1 b542 b305 (neg2 b84) (neg2 b59)

theorem d11986 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ v 19 ∨ ¬ v 85 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b340 : v 340 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b104 : v 104 := u2x1 h.g20.c1788 (neg2 b340)
  have b14 : v 14 := u7x0 (d11985 v h) (neg2 b340) b19 (neg2 b85) b377 b10 (neg2 b59)
  have b450 : ¬ v 450 := u13x0 (d11983 v h) (neg2 b14) (neg2 b340) b19 (neg2 b3) b202 b197 b576 (neg2 b69) b575 b313 b79 (neg2 b59)
  have b292 : v 292 := u10x1 (d11984 v h) (neg2 b14) (neg2 b340) b19 (neg2 b85) b17 b313 b289 b79 (neg2 b59)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b51 : v 51 := u3x2 h.g16.c1422 (neg2 b292) (neg2 b104)
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b43 : v 43 := u3x2 h.g20.c1794 (neg2 b340) (neg2 b103)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b41) (neg2 b43) (neg2 b51)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b364 : ¬ v 364 := u3x0 h.g22.c1976 (neg2 b103) b47
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  exact u5x5 (d10105 v h) b90 b364 (neg2 b359) b361 b360

theorem d11987 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 292 ∨ ¬ v 14 ∨ v 19 ∨ ¬ v 3 ∨ v 202 ∨ v 197 ∨ v 576 ∨ ¬ v 69 ∨ v 575 ∨ v 361 ∨ v 79 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b449 : v 449 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b100 : ¬ v 100 := u3x1 h.g16.c1419 (neg2 b292) b19
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b199 : ¬ v 199 := u2x0 h.g11.c986 (neg2 b103)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b364 : ¬ v 364 := u3x0 h.g22.c1976 (neg2 b103) b47
  have b43 : v 43 := u6x5 (d9848 v h) b79 (neg2 b76) b198 b199 b197
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b55 : ¬ v 55 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b41) (neg2 b43) (neg2 b49)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  exact u6x6 (d9852 v h) b79 (neg2 b77) b203 b204 b202 b51

theorem d11988 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 14 ∨ v 340 ∨ v 19 ∨ ¬ v 85 ∨ v 17 ∨ v 361 ∨ v 337 ∨ v 79 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b100 : ¬ v 100 := u3x1 h.g16.c1419 (neg2 b292) b19
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b449 : ¬ v 449 := u13x0 (d11987 v h) (neg2 b292) (neg2 b14) b19 (neg2 b3) b202 b197 b576 (neg2 b69) b575 b361 b79 (neg2 b59)
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b6 : v 6 := u7x0 (d10081 v h) (neg2 b85) b340 b337 (neg2 b335) b339 b336
  have b55 : ¬ v 55 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  exact u6x6 (d9852 v h) b79 (neg2 b77) b203 b204 b202 b51

theorem d11989 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 14 ∨ v 19 ∨ ¬ v 85 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b450 : v 450 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b340 : ¬ v 340 := u6x0 (d11986 v h) b19 (neg2 b85) b377 b10 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b292 : ¬ v 292 := u11x0 (d11988 v h) (neg2 b14) b340 b19 (neg2 b85) b17 b361 b337 b79 b339 (neg2 b59)
  have b6 : v 6 := u12x11 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x0 (d11982 v h) b377 b10 (neg2 b59)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b312 : ¬ v 312 := u2x0 h.g17.c1561 (neg2 b59)
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  have b49 : v 49 := u2x1 h.g26.c2333 (neg2 b450)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b90 : v 90 := u6x0 (d10077 v h) b340 b337 (neg2 b335) b339 b336
  have b55 : ¬ v 55 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b509 : ¬ v 509 := u3x0 h.g29.c2566 (neg2 b311) b39
  have b316 : v 316 := u6x2 (d10054 v h) b55 (neg2 b90) b312 b313 (neg2 b311)
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  have b347 : v 347 := u4x1 (d11740 v h) b33 b509 (neg2 b59)
  have b104 : ¬ v 104 := u3x1 h.g18.c1604 (neg2 b316) b55
  have b352 : v 352 := u7x2 (d10095 v h) b10 (neg2 b85) (neg2 b347) b349 b351 b348
  exact u2x2 h.g21.c1878 (neg2 b352) b104

theorem d11990 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 19 ∨ ¬ v 85 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b340 : ¬ v 340 := u6x0 (d11986 v h) b19 (neg2 b85) b377 b10 (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x0 (d11982 v h) b377 b10 (neg2 b59)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b292 : ¬ v 292 := u11x0 (d11988 v h) (neg2 b14) b340 b19 (neg2 b85) b17 b361 b337 b79 b339 (neg2 b59)
  have b6 : v 6 := u12x11 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b450 : ¬ v 450 := u7x0 (d11989 v h) (neg2 b14) b19 (neg2 b85) b377 b10 (neg2 b59)
  have b449 : v 449 := u4x1 (d9743 v h) (neg2 b59) b450 b17
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b89 : v 89 := u6x0 (d10021 v h) b292 b291 b289 b288 (neg2 b287)
  have b47 : ¬ v 47 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b364 : v 364 := u6x2 (d10109 v h) b47 (neg2 b89) (neg2 b359) b361 b360
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b509 : v 509 := u5x2 (d10125 v h) b39 (neg2 b359) b508 b507
  have b103 : ¬ v 103 := u3x1 h.g22.c1976 (neg2 b364) b47
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  exact u7x7 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b303 b304

theorem d11991 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 39 ∨ ¬ v 364 ∨ v 199 ∨ v 234 ∨ ¬ v 41 ∨ ¬ v 38 ∨ v 218 ∨ ¬ v 3 ∨ v 217 ∨ ¬ v 35 ∨ ¬ v 36 ∨ v 197 ∨ v 79 ∨ v 80 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : v 364 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b31 : v 31 := u3x2 h.g22.c1974 (neg2 b364) (neg2 b101)
  have b46 : ¬ v 46 := u4x2 h.g6.c530 (neg2 b38) (neg2 b39) (neg2 b47)
  have b44 : ¬ v 44 := u4x2 h.g6.c525 (neg2 b36) (neg2 b39) (neg2 b47)
  have b27 : ¬ v 27 := u4x0 h.g5.c437 (neg2 b31) (neg2 b35) (neg2 b39)
  have b232 : ¬ v 232 := u2x0 h.g13.c1119 b46
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b233 : v 233 := u6x2 (d9872 v h) b80 (neg2 b76) b234 b44 b232
  exact u2x2 h.g13.c1120 (neg2 b233) b94

theorem d11992 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 38 ∨ ¬ v 102 ∨ ¬ v 16 ∨ v 14 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 35 ∨ ¬ v 36 ∨ v 197 ∨ v 182 ∨ v 576 ∨ v 575 ∨ v 361 ∨ v 289 ∨ v 79 ∨ v 80 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b449 : v 449 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b360 : ¬ v 360 := u2x0 h.g22.c1933 (neg2 b59)
  have b287 : v 287 := u2x1 h.g26.c2328 (neg2 b449)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b234 : ¬ v 234 := u2x0 h.g13.c1125 b48
  have b199 : ¬ v 199 := u2x0 h.g11.c987 b48
  have b364 : v 364 := u6x2 (d10107 v h) b14 (neg2 b85) (neg2 b359) b361 b360
  have b39 : v 39 := u3x2 h.g22.c1975 (neg2 b364) (neg2 b102)
  have b6 : ¬ v 6 := u16x0 (d11991 v h) (neg2 b39) (neg2 b364) b199 b234 (neg2 b41) (neg2 b38) b218 (neg2 b3) b217 (neg2 b35) (neg2 b36) b197 b79 b80 (neg2 b59)
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b292 : v 292 := u7x2 (d10025 v h) b6 (neg2 b85) b291 b289 b288 (neg2 b287)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  exact u3x3 h.g16.c1419 (neg2 b292) (neg2 b100) b19

theorem d11993 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 85 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x0 (d11982 v h) b377 b10 (neg2 b59)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b79 : ¬ v 79 := u2x1 h.g26.c2278 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b340 : ¬ v 340 := u6x0 (d11986 v h) b19 (neg2 b85) b377 b10 (neg2 b59)
  have b14 : ¬ v 14 := u6x0 (d11990 v h) b19 (neg2 b85) b377 b10 (neg2 b59)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b449 : ¬ v 449 := u19x0 (d11992 v h) (neg2 b38) (neg2 b102) (neg2 b16) b14 b19 (neg2 b3) (neg2 b85) (neg2 b35) (neg2 b36) b197 b182 b576 b575 b361 b289 b79 b80 (neg2 b59)
  have b450 : v 450 := u4x2 (d9743 v h) (neg2 b59) b449 b17
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  have b6 : v 6 := u7x0 (d10081 v h) (neg2 b85) b340 b337 (neg2 b335) b339 b336
  have b5 : v 5 := u7x0 (d10079 v h) (neg2 b84) b340 b337 (neg2 b335) b339 b336
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : ¬ v 213 := u8x0 (d11884 v h) b15 (neg2 b16) b612 (neg2 b102) (neg2 b6) b377 (neg2 b59)
  exact u6x6 (d9856 v h) b80 (neg2 b57) b7 b213 b212 b214

theorem d11994 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u4x0 (d11982 v h) b377 b10 (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b19 : v 19 := u5x0 (d11993 v h) (neg2 b85) b377 b10 (neg2 b59)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b20 : ¬ v 20 := u4x1 h.g4.c350 (neg2 b19) (neg2 b35) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c352 (neg2 b19) (neg2 b35) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : v 509 := u4x2 (d11740 v h) b33 b347 (neg2 b59)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d11995 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b339 : ¬ v 339 := u3x0 (d11847 v h) b10 (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b337 : ¬ v 337 := u2x0 h.g20.c1767 (neg2 b61)
  have b17 : ¬ v 17 := u4x0 (d11922 v h) b377 b10 (neg2 b59)
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : v 95 := u4x0 (d11975 v h) b377 b10 (neg2 b59)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b33 : ¬ v 33 := u4x0 (d11982 v h) b377 b10 (neg2 b59)
  have b85 : ¬ v 85 := u4x0 (d11994 v h) b377 b10 (neg2 b59)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b34 : v 34 := u3x2 h.g9.c771 (neg2 b138) (neg2 b95)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b7 : v 7 := u5x1 (d10323 v h) (neg2 b98) b208 b207 b206
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b335 : ¬ v 335 := u7x4 (d10079 v h) b5 (neg2 b84) b340 b337 b339 b336
  have b287 : ¬ v 287 := u7x6 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d11996 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 1 ∨ v 22 ∨ v 5 ∨ v 576 ∨ v 575 ∨ v 19 ∨ ¬ v 84 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b305 : ¬ v 305 := u6x1 (d10202 v h) b22 b576 b578 b575 (neg2 b93)
  exact u5x5 (d11868 v h) b1 b542 b305 (neg2 b84) (neg2 b59)

theorem d11998 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 292 ∨ v 22 ∨ v 539 ∨ v 11 ∨ v 5 ∨ v 17 ∨ v 575 ∨ v 19 ∨ ¬ v 84 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  have b578 : v 578 := u6x3 (d10203 v h) b19 (neg2 b287) b576 b575 (neg2 b93)
  have b289 : v 289 := u7x4 (d10023 v h) b5 (neg2 b84) b292 b291 b288 (neg2 b287)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b353 : ¬ v 353 := u3x1 h.g35.c3079 (neg2 b578) b22
  have b82 : v 82 := u2x1 h.g16.c1394 (neg2 b289)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b64 : ¬ v 64 := u5x0 (d9723 v h) (neg2 b380) b11 b401 b402
  exact u2x2 h.g31.c2677 (neg2 b540) b64

theorem d11999 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 539 ∨ v 11 ∨ v 5 ∨ v 58 ∨ v 17 ∨ v 575 ∨ v 19 ∨ ¬ v 84 ∨ v 339 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b576 : ¬ v 576 := u3x0 h.g35.c3058 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b336 : ¬ v 336 := u2x0 h.g20.c1752 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b445 : ¬ v 445 := u11x0 (d11998 v h) b292 b22 b539 b11 b5 b17 b575 b19 (neg2 b84) (neg2 b59)
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b337 : v 337 := u7x3 (d10079 v h) b5 (neg2 b84) b340 (neg2 b335) b339 b336
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b305 : ¬ v 305 := u6x1 (d10202 v h) b22 b576 b578 b575 (neg2 b93)
  have b83 : v 83 := u2x1 h.g20.c1766 (neg2 b337)
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b380 : v 380 := u2x0 h.g30.c2660 (neg2 b83)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  exact u5x5 (d9723 v h) (neg2 b64) (neg2 b380) b11 b401 b402

theorem d12003 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 576 ∨ v 444 ∨ v 17 ∨ v 575 ∨ v 19 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : ¬ v 287 := u6x1 (d10203 v h) b19 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d12004 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 576 ∨ v 444 ∨ v 17 ∨ v 19 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g35.c3076 (neg2 b578) (neg2 b335) b19

theorem d12005 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 596 ∨ v 540 ∨ v 539 ∨ v 595 ∨ v 11 ∨ v 5 ∨ ¬ v 98 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b542 : v 542 := u6x2 (d10129 v h) b5 (neg2 b287) b540 b539 (neg2 b84)
  have b598 : v 598 := u6x5 (d10244 v h) b5 (neg2 b287) (neg2 b98) b595 b596
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g37.c3294 (neg2 b598) (neg2 b353) b11

theorem d12010 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 27 ∨ v 476 ∨ v 608 ∨ v 475 ∨ v 607 ∨ v 28 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b477 : v 477 := u5x2 (d10366 v h) (neg2 b335) b27 b476 b475
  have b293 : ¬ v 293 := u6x1 (d10264 v h) b28 b610 b608 (neg2 b101) b607
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d12017 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 13 ∨ v 79 ∨ ¬ v 7 ∨ ¬ v 38 ∨ v 189 ∨ ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b30 : ¬ v 30 := u4x1 h.g5.c440 (neg2 b28) (neg2 b36) (neg2 b38)
  have b27 : ¬ v 27 := u4x0 h.g5.c434 (neg2 b28) (neg2 b35) (neg2 b36)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : ¬ v 31 := u4x3 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b28)
  exact u2x2 h.g11.c956 (neg2 b188) b31

theorem d12026 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 571 ∨ v 411 ∨ v 490 ∨ v 347 ∨ ¬ v 25 ∨ ¬ v 17 ∨ v 8 ∨ ¬ v 35 ∨ v 137 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b377 : v 377 := u3x0 (d11995 v h) b10 (neg2 b59)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b509 : v 509 := u4x2 (d11740 v h) b33 b347 (neg2 b59)
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  have b62 : v 62 := u5x0 (d9956 v h) (neg2 b377) b490 b27 b489
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u3x3 h.g34.c3034 (neg2 b574) (neg2 b329) b4

theorem d12027 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 3 ∨ v 571 ∨ v 443 ∨ v 444 ∨ v 445 ∨ v 137 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b572 : ¬ v 572 := u3x0 h.g34.c3017 (neg2 b59) b3
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b414 : v 414 := u4x2 (d10474 v h) (neg2 b59) b3 b413
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b23 : v 23 := u5x0 (d10348 v h) (neg2 b359) b445 b443 b444
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  have b4 : v 4 := u3x2 h.g34.c3034 (neg2 b574) (neg2 b329)
  exact u4x4 h.g2.c180 (neg2 b4) (neg2 b14) (neg2 b18) (neg2 b23)

theorem d12028 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 25 ∨ v 444 ∨ v 445 ∨ ¬ v 17 ∨ v 8 ∨ ¬ v 35 ∨ v 137 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b443 : ¬ v 443 := u3x2 (d11635 v h) b21 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b571 : ¬ v 571 := u3x0 h.g34.c3012 (neg2 b379) b10
  have b3 : ¬ v 3 := u12x0 (d12026 v h) b571 b411 b490 b347 (neg2 b25) (neg2 b17) b8 (neg2 b35) b137 b10 (neg2 b59)
  have b299 : ¬ v 299 := u9x0 (d12027 v h) b3 b571 b443 b444 b445 b137 b10 (neg2 b59)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : v 33 := u4x0 (d11740 v h) b347 b509 (neg2 b59)
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  have b78 : v 78 := u8x6 (d11902 v h) b3 (neg2 b33) b169 b164 b159 (neg2 b17) (neg2 b59)
  exact u2x2 h.g29.c2538 (neg2 b507) (neg2 b78)

theorem d12029 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 443 ∨ v 445 ∨ ¬ v 17 ∨ ¬ v 25 ∨ v 444 ∨ ¬ v 35 ∨ v 137 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b94 : ¬ v 94 := u4x3 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b25)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b576 : ¬ v 576 := u10x0 (d12028 v h) (neg2 b25) b444 b445 (neg2 b17) b8 (neg2 b35) b137 b10 (neg2 b59)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b377 : v 377 := u3x0 (d11995 v h) b10 (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b299 : ¬ v 299 := u9x0 (d12027 v h) b3 b571 b443 b444 b445 b137 b10 (neg2 b59)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b33 : v 33 := u4x0 (d11740 v h) b347 b509 (neg2 b59)
  have b78 : v 78 := u8x6 (d11902 v h) b3 (neg2 b33) b169 b164 b159 (neg2 b17) (neg2 b59)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g5.c422 (neg2 b25) (neg2 b33) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g5.c423 (neg2 b25) (neg2 b33) (neg2 b36)
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b575 : ¬ v 575 := u2x0 h.g34.c3043 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b612 : ¬ v 612 := u7x0 (d11734 v h) b34 b37 b347 b509 (neg2 b18) (neg2 b17)
  have b476 : v 476 := u9x6 (d7311 v h) (neg2 b377) b443 b19 b444 b576 b27 b20 (neg2 b93)
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b414 : v 414 := u6x3 (d4425 v h) (neg2 b78) b26 b608 b610 (neg2 b101)
  have b31 : v 31 := u6x0 (d10266 v h) (neg2 b311) b610 b608 (neg2 b101) b607
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b39 : ¬ v 39 := u4x3 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  exact u5x5 (d10277 v h) b39 (neg2 b311) b614 b612 (neg2 b102)

theorem d12030 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 445 ∨ ¬ v 17 ∨ ¬ v 25 ∨ v 444 ∨ ¬ v 35 ∨ v 137 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b94 : ¬ v 94 := u4x3 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b25)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b576 : ¬ v 576 := u10x0 (d12028 v h) (neg2 b25) b444 b445 (neg2 b17) b8 (neg2 b35) b137 b10 (neg2 b59)
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b377 : v 377 := u3x0 (d11995 v h) b10 (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b3 : v 3 := u10x0 (d12029 v h) b443 b445 (neg2 b17) (neg2 b25) b444 (neg2 b35) b137 b10 (neg2 b59)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b509 : v 509 := u4x2 (d11740 v h) b33 b347 (neg2 b59)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u6x6 (d10206 v h) b21 (neg2 b299) b576 b578 b575 (neg2 b93)

theorem d12031 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 547 ∨ v 575 ∨ v 23 ∨ v 33 ∨ v 548 ∨ ¬ v 31 ∨ ¬ v 3 ∨ v 79 ∨ v 576 ∨ v 199 ∨ v 21 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b86 : ¬ v 86 := u6x2 (d10150 v h) b21 (neg2 b299) b548 b547 b550
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g5.c454 (neg2 b25) (neg2 b31) (neg2 b41)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d12032 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ ¬ v 17 ∨ ¬ v 25 ∨ v 444 ∨ ¬ v 35 ∨ v 85 ∨ v 10 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 (d10691 v h) (neg2 b75)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b94 : ¬ v 94 := u4x3 (d9475 v h) (neg2 b17) (neg2 b138) (neg2 b25)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b377 : v 377 := u3x0 (d11995 v h) b10 (neg2 b59)
  have b77 : v 77 := u2x0 h.g18.c1652 (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b576 : ¬ v 576 := u10x0 (d12028 v h) (neg2 b25) b444 b445 (neg2 b17) b8 (neg2 b35) b137 b10 (neg2 b59)
  have b443 : v 443 := u9x0 (d12030 v h) b445 (neg2 b17) (neg2 b25) b444 (neg2 b35) b137 b10 (neg2 b59)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b379 : ¬ v 379 := u3x1 h.g26.c2295 (neg2 b443) b21
  have b411 : v 411 := u3x0 (d10454 v h) (neg2 b443) (neg2 b138)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b23 : ¬ v 23 := u4x1 h.g3.c314 (neg2 b17) (neg2 b25) (neg2 b31)
  have b575 : ¬ v 575 := u3x0 h.g34.c3051 (neg2 b377) b19
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b299 : ¬ v 299 := u15x0 (d12031 v h) b547 b575 b23 b33 b548 (neg2 b31) (neg2 b3) b79 b576 b199 b21 (neg2 b25) (neg2 b6) (neg2 b59)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : v 514 := u4x2 (d9771 v h) (neg2 b59) b513 b33
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g5.c482 (neg2 b25) (neg2 b31) (neg2 b49)
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  exact u2x2 h.g10.c860 (neg2 b168) b55

theorem d12043 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 9 ∨ ¬ v 64 ∨ v 12 ∨ v 10 ∨ v 540 ∨ v 539 ∨ ¬ v 84 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b414 : v 414 := u5x2 (d10419 v h) (neg2 b64) b12 b413 b411
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g25.c2195 (neg2 b414) (neg2 b353) b12

theorem d12046 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ ¬ v 507 ∨ v 207 ∨ v 206 ∨ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u6x0 (d10510 v h) b475 (neg2 b507) b208 b207 b206
  exact u5x5 (d10324 v h) (neg2 b476) (neg2 b507) b208 b207 b206

theorem d12048 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 475 ∨ ¬ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b35 : v 35 := u3x2 h.g29.c2546 (neg2 b507) (neg2 b377)
  have b27 : v 27 := u3x2 h.g27.c2420 (neg2 b475) (neg2 b377)
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d12049 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 69 ∨ v 3 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 25 ∨ ¬ v 75 ∨ v 361 ∨ v 313 ∨ ¬ v 74 ∨ v 79 ∨ v 78 ∨ ¬ v 33 ∨ ¬ v 173 ∨ v 189 ∨ ¬ v 102 ∨ ¬ v 36 ∨ v 206 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b138 : v 138 := u3x2 (d10455 v h) (neg2 b59) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b99 : ¬ v 99 := u5x3 (d11095 v h) b8 b207 (neg2 b92) b206
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b17 : ¬ v 17 := u8x5 (d11902 v h) b3 (neg2 b33) b169 b164 b159 b78 (neg2 b59)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : ¬ v 39 := u4x3 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b49 : ¬ v 49 := u15x1 (d11951 v h) b39 b167 b162 b157 (neg2 b33) (neg2 b18) b169 b164 (neg2 b102) b17 b313 b79 b78 (neg2 b59)
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b199 : v 199 := u15x6 (d11972 v h) b49 b4 (neg2 b92) b3 b162 (neg2 b33) b164 (neg2 b102) b17 b361 b79 b78 (neg2 b61) (neg2 b59)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  exact u2x2 h.g11.c985 (neg2 b199) b100

theorem d12050 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 35 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 79 ∨ ¬ v 33 ∨ v 194 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d12051 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 377 ∨ ¬ v 25 ∨ ¬ v 75 ∨ v 361 ∨ v 68 ∨ v 313 ∨ ¬ v 74 ∨ v 79 ∨ v 78 ∨ ¬ v 33 ∨ ¬ v 173 ∨ ¬ v 29 ∨ v 189 ∨ v 154 ∨ ¬ v 102 ∨ ¬ v 36 ∨ v 206 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b10 : v 10 := u3x1 (d11995 v h) b377 (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b25) (neg2 b29)
  have b137 : ¬ v 137 := u3x0 (d7336 v h) b3 (neg2 b59)
  have b85 : ¬ v 85 := u4x3 (d10529 v h) b3 (neg2 b59) b136
  have b69 : v 69 := u4x3 (d10472 v h) b3 (neg2 b72) b68
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b35 : ¬ v 35 := u21x0 (d12049 v h) b27 (neg2 b6) (neg2 b69) b3 (neg2 b59) (neg2 b61) (neg2 b25) (neg2 b75) b361 b313 (neg2 b74) b79 b78 (neg2 b33) (neg2 b173) b189 (neg2 b102) (neg2 b36) b206 b207
  have b86 : v 86 := u10x0 (d12050 v h) b35 b27 (neg2 b25) (neg2 b75) (neg2 b74) b79 (neg2 b33) b194 b189
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d12052 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ v 157 ∨ v 152 ∨ ¬ v 25 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 78 ∨ ¬ v 33 ∨ v 159 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  exact u4x4 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d12053 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 475 ∨ ¬ v 507 ∨ ¬ v 173 ∨ ¬ v 101 ∨ ¬ v 36 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b377 : ¬ v 377 := u3x0 (d12048 v h) (neg2 b475) (neg2 b507)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b25 : v 25 := u2x0 (d8420 v h) (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b25) (neg2 b29)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b69 : v 69 := u4x3 (d10472 v h) b3 (neg2 b72) b68
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b17 : ¬ v 17 := u11x0 (d12052 v h) (neg2 b18) b157 b152 (neg2 b25) (neg2 b75) (neg2 b74) b78 (neg2 b33) b159 b154
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b35 : v 35 := u10x1 (d12050 v h) b86 b27 (neg2 b25) (neg2 b75) (neg2 b74) b79 (neg2 b33) b194 b189
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g5.c426 (neg2 b25) (neg2 b31) (neg2 b33)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b381 : ¬ v 381 := u3x1 h.g29.c2549 (neg2 b507) b39
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b13 : v 13 := u10x5 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b575 b576 (neg2 b61) (neg2 b93)
  have b88 : ¬ v 88 := u11x0 (d6337 v h) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312 b575
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b21 : ¬ v 21 := u4x2 h.g2.c191 (neg2 b10) (neg2 b12) (neg2 b22)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c195 (neg2 b12) (neg2 b22) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b414 : ¬ v 414 := u9x0 (d11246 v h) (neg2 b12) (neg2 b22) (neg2 b60) b612 (neg2 b102) b3 (neg2 b92) b16
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b413 : v 413 := u5x3 (d10420 v h) (neg2 b65) b14 b414 b411
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b444 : ¬ v 444 := u3x0 (d10450 v h) (neg2 b413) (neg2 b138)
  exact u11x11 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27

theorem d12054 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 22 ∨ v 109 ∨ v 252 ∨ v 339 ∨ v 291 ∨ v 20 ∨ v 27 ∨ ¬ v 35 ∨ ¬ v 69 ∨ v 10 ∨ v 443 ∨ ¬ v 61 ∨ ¬ v 507 ∨ v 223 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b24 : ¬ v 24 := u4x3 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b22)
  have b382 : ¬ v 382 := u3x1 h.g29.c2550 (neg2 b507) b40
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  exact u11x11 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27

theorem d12055 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 18 ∨ v 27 ∨ v 39 ∨ v 17 ∨ v 10 ∨ v 443 ∨ ¬ v 61 ∨ ¬ v 507 ∨ ¬ v 93 ∨ ¬ v 101 ∨ ¬ v 36 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b79 : ¬ v 79 := u2x1 h.g29.c2539 (neg2 b507)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b69 : v 69 := u4x3 (d10471 v h) (neg2 b73) b17 b68
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b381 : ¬ v 381 := u3x1 h.g29.c2549 (neg2 b507) b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b13 : v 13 := u10x5 (d6587 v h) (neg2 b84) b316 b364 b313 b361 b575 b576 (neg2 b61) (neg2 b93)
  have b88 : ¬ v 88 := u11x0 (d6337 v h) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312 b575
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b137 : v 137 := u16x0 (d12054 v h) (neg2 b22) b109 b252 b339 b291 b20 b27 (neg2 b35) (neg2 b69) b10 b443 (neg2 b61) (neg2 b507) b223 (neg2 b101)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b335 : ¬ v 335 := u6x3 (d10077 v h) b90 b340 b337 b339 b336
  have b287 : ¬ v 287 := u6x5 (d10021 v h) b89 b292 b291 b289 b288
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u2x2 h.g26.c2308 (neg2 b445) b287

end Cached8101.AsymSevenEight
