import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightInput

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d4021 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 100 ∨ ¬ v 40 ∨ ¬ v 24 ∨ v 241 ∨ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b36 : ¬ v 36 := u4x2 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b40)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  exact u3x3 h.g12.c1054 (neg2 b209) (neg2 b102) b36

theorem d4040 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 139 ∨ v 136 ∨ v 3 ∨ v 135 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b137 : ¬ v 137 := u2x1 h.g40.c3567 (neg2 b70)
  have b92 : ¬ v 92 := u3x1 h.g7.c630 (neg2 b70) b3
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  exact u2x2 h.g9.c767 (neg2 b138) b92

theorem d4042 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 244 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g10.c914 (neg2 b174) (neg2 b99)
  have b10 : v 10 := u3x2 h.g13.c1190 (neg2 b244) (neg2 b99)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d4046 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 444 ∨ v 443 ∨ v 337 ∨ v 289 ∨ v 290 ∨ v 338 ∨ v 340 ∨ v 292 ∨ ¬ v 92 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b288 : ¬ v 288 := u2x0 h.g16.c1387 (neg2 b66)
  have b339 : ¬ v 339 := u3x0 h.g20.c1783 (neg2 b92) b6
  have b291 : ¬ v 291 := u3x0 h.g16.c1411 (neg2 b92) b6
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4047 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 604 ∨ v 603 ∨ v 5 ∨ v 372 ∨ v 373 ∨ v 15 ∨ v 19 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inl z))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b605 : ¬ v 605 := u3x0 h.g38.c3365 (neg2 b287) b19
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b365 : ¬ v 365 := u3x1 h.g23.c2071 (neg2 b375) b15
  exact u2x2 h.g38.c3370 (neg2 b606) b365

theorem d4048 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 382 ∨ v 540 ∨ v 373 ∨ v 15 ∨ v 19 ∨ ¬ v 100 ∨ v 178 ∨ ¬ v 84 ∨ v 175 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b539 : ¬ v 539 := u3x0 h.g31.c2676 (neg2 b382) b15
  have b372 : ¬ v 372 := u3x0 h.g23.c2046 (neg2 b382) b15
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b176 : v 176 := u6x2 h.g10.c932 b5 b175 b177 b178 b179
  have b79 : v 79 := u2x1 h.g10.c921 (neg2 b176)
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b603 : ¬ v 603 := u2x0 h.g37.c3341 (neg2 b79)
  have b604 : ¬ v 604 := u2x0 h.g38.c3354 (neg2 b79)
  have b287 : ¬ v 287 := u9x0 (d4047 v h) b604 b603 b5 b372 b373 b15 b19 (neg2 b100)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b606 : ¬ v 606 := u3x0 h.g38.c3373 (neg2 b335) b19
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b317 : ¬ v 317 := u3x1 h.g31.c2693 (neg2 b541) b15
  exact u2x2 h.g38.c3362 (neg2 b605) b317

theorem d4049 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 478 ∨ ¬ v 446 ∨ v 475 ∨ v 205 := by
  apply Classical.byContradiction
  intro rejected
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inl z))
  have b446 : v 446 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b476 : ¬ v 476 := u4x3 h.g41.c3862 (neg2 b174) (neg2 b209) (neg2 b446)
  have b477 : ¬ v 477 := u4x3 h.g41.c3863 (neg2 b174) (neg2 b209) (neg2 b446)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d4072 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 174 ∨ v 171 ∨ v 578 ∨ v 550 ∨ ¬ v 287 ∨ ¬ v 79 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b575 : ¬ v 575 := u2x0 h.g34.c3044 (neg2 b79)
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b547 : ¬ v 547 := u2x0 h.g31.c2747 (neg2 b79)
  have b549 : ¬ v 549 := u3x0 h.g32.c2771 (neg2 b287) b19
  have b577 : ¬ v 577 := u3x0 h.g35.c3068 (neg2 b287) b19
  have b86 : ¬ v 86 := u5x0 h.g31.c2743 b547 b548 b549 b550
  have b93 : ¬ v 93 := u5x0 h.g34.c3040 b575 b576 b577 b578
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u5x5 h.g10.c874 b170 b171 b172 b173 b174

theorem d4073 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 174 ∨ v 171 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b172 : ¬ v 172 := u2x0 h.g41.c3878 (neg2 b241)
  have b173 : ¬ v 173 := u2x0 h.g41.c3886 (neg2 b241)
  exact u5x5 h.g10.c874 b170 b171 b172 b173 b174

theorem d4085 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 391 ∨ v 387 ∨ v 392 ∨ v 388 ∨ v 5 ∨ v 7 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inl z))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b388 : ¬ v 388 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d4086 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 323 ∨ v 547 ∨ ¬ v 275 ∨ v 447 ∨ v 19 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b447 : ¬ v 447 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b549 : ¬ v 549 := u3x0 h.g32.c2769 (neg2 b275) b17
  have b448 : v 448 := u5x2 h.g26.c2334 b17 b447 b449 b450
  have b548 : v 548 := u5x2 h.g31.c2743 (neg2 b86) b547 b549 b550
  have b61 : v 61 := u2x1 h.g26.c2326 (neg2 b448)
  exact u3x3 h.g32.c2763 (neg2 b548) (neg2 b61) b19

theorem d4087 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 547 ∨ ¬ v 275 ∨ ¬ v 371 ∨ v 19 ∨ v 28 ∨ ¬ v 29 ∨ ¬ v 87 ∨ ¬ v 21 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b17 : v 17 := u7x0 (d4086 v h) (neg2 b323) b547 (neg2 b275) b447 b19 (neg2 b86)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b480 : v 480 := u5x2 h.g28.c2460 b25 b479 b481 b482
  have b553 : ¬ v 553 := u3x0 h.g32.c2810 (neg2 b275) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b62 : v 62 := u2x1 h.g28.c2452 (neg2 b480)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b551 : ¬ v 551 := u3x0 h.g32.c2793 (neg2 b371) b25
  exact u5x5 h.g32.c2784 (neg2 b87) b551 b552 b553 b554

theorem d4088 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 69 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4090 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 387 ∨ v 59 ∨ v 391 ∨ v 5 ∨ v 7 ∨ ¬ v 36 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u4x4 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d4091 (v : Nat → Prop) (h : Inputs v) : v 387 ∨ v 547 ∨ v 59 ∨ v 391 ∨ v 5 ∨ v 7 ∨ v 19 ∨ v 28 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 87 ∨ ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b387 : ¬ v 387 := fun z => rejected (Or.inl z)
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b275 : v 275 := u8x0 (d4090 v h) b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)
  have b323 : ¬ v 323 := u10x0 (d4087 v h) b547 (neg2 b275) (neg2 b371) b19 b28 (neg2 b29) (neg2 b87) (neg2 b21) (neg2 b86)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d4092 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 69 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4093 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 242 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b88 : v 88 := u2x1 h.g13.c1174 (neg2 b242)
  have b209 : ¬ v 209 := u2x0 h.g42.c3936 (neg2 b242)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b208 : ¬ v 208 := u2x0 h.g42.c3927 (neg2 b242)
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b36 : v 36 := u3x2 h.g12.c1040 (neg2 b207) (neg2 b88)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b20 : v 20 := u3x2 h.g12.c1039 (neg2 b207) (neg2 b86)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b29 : v 29 := u3x2 h.g13.c1178 (neg2 b242) (neg2 b87)
  have b21 : v 21 := u3x2 h.g13.c1177 (neg2 b242) (neg2 b86)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b84 : ¬ v 84 := u3x1 h.g12.c1037 (neg2 b207) b7
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b59 : v 59 := u14x2 (d4091 v h) b387 b547 b391 b5 b7 b19 b28 (neg2 b29) (neg2 b36) (neg2 b87) (neg2 b35) (neg2 b21) (neg2 b86)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4094 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 5 ∨ ¬ v 67 ∨ v 387 ∨ v 9 ∨ ¬ v 29 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d4095 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 67 ∨ v 547 ∨ v 387 ∨ v 9 ∨ v 19 ∨ v 28 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 87 ∨ ¬ v 21 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b323 : v 323 := u7x0 (d4094 v h) b5 (neg2 b67) b387 b9 (neg2 b29) (neg2 b27)
  have b275 : ¬ v 275 := u10x2 (d4087 v h) (neg2 b323) b547 (neg2 b371) b19 b28 (neg2 b29) (neg2 b87) (neg2 b21) (neg2 b86)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d4096 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 7 ∨ v 395 ∨ v 396 ∨ v 392 ∨ v 391 ∨ v 9 ∨ ¬ v 20 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b395 : ¬ v 395 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52) (neg2 b53)

theorem d4097 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 547 ∨ v 387 ∨ v 391 ∨ v 9 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 87 ∨ ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inl z))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b59 : ¬ v 59 := u2x1 h.g7.c600 (neg2 b67)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b5 : v 5 := u12x0 (d4095 v h) (neg2 b67) b547 b387 b9 b19 b28 (neg2 b29) (neg2 b27) (neg2 b87) (neg2 b21) (neg2 b86)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b275 : v 275 := u9x0 (d4096 v h) b7 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)
  have b323 : ¬ v 323 := u10x0 (d4087 v h) b547 (neg2 b275) (neg2 b371) b19 b28 (neg2 b29) (neg2 b87) (neg2 b21) (neg2 b86)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d4098 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 395 ∨ v 396 ∨ v 392 ∨ ¬ v 371 ∨ v 547 ∨ v 391 ∨ v 9 ∨ v 19 ∨ ¬ v 29 ∨ ¬ v 20 ∨ ¬ v 87 ∨ ¬ v 21 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b395 : ¬ v 395 := fun z => rejected (Or.inr (Or.inl z))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b275 : v 275 := u9x0 (d4096 v h) b7 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)
  have b323 : ¬ v 323 := u10x0 (d4087 v h) b547 (neg2 b275) (neg2 b371) b19 b28 (neg2 b29) (neg2 b87) (neg2 b21) (neg2 b86)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d4099 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 5 ∨ v 395 ∨ v 396 ∨ v 388 ∨ v 387 ∨ v 9 ∨ ¬ v 29 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b395 : ¬ v 395 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b388 : ¬ v 388 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d4100 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b205 : ¬ v 205 := u2x1 h.g41.c3837 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : v 88 := u2x1 h.g13.c1174 (neg2 b242)
  have b21 : v 21 := u3x2 h.g13.c1177 (neg2 b242) (neg2 b86)
  have b208 : ¬ v 208 := u2x0 h.g42.c3927 (neg2 b242)
  have b209 : ¬ v 209 := u2x0 h.g42.c3936 (neg2 b242)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b20 : v 20 := u3x2 h.g12.c1039 (neg2 b207) (neg2 b86)
  have b36 : v 36 := u3x2 h.g12.c1040 (neg2 b207) (neg2 b88)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b29 : v 29 := u3x2 h.g13.c1178 (neg2 b242) (neg2 b87)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u3x0 (d4093 v h) (neg2 b242) (neg2 b172)
  have b84 : ¬ v 84 := u3x1 h.g13.c1175 (neg2 b242) b9
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b67 : ¬ v 67 := u13x0 (d4097 v h) b547 b387 b391 b9 (neg2 b29) (neg2 b27) (neg2 b36) (neg2 b20) (neg2 b87) (neg2 b35) (neg2 b21) (neg2 b86)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b371 : v 371 := u2x0 h.g22.c2024 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b7 : v 7 := u14x0 (d4098 v h) b395 b396 b392 (neg2 b371) b547 b391 b9 b19 (neg2 b29) (neg2 b20) (neg2 b87) (neg2 b21) (neg2 b86)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b323 : v 323 := u9x0 (d4099 v h) b5 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b275 : ¬ v 275 := u10x2 (d4087 v h) (neg2 b323) b547 (neg2 b371) b19 b28 (neg2 b29) (neg2 b87) (neg2 b21) (neg2 b86)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d4101 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 379 ∨ ¬ v 275 ∨ ¬ v 371 ∨ v 37 ∨ v 510 ∨ ¬ v 323 ∨ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b555 : ¬ v 555 := u3x0 h.g32.c2838 (neg2 b379) b37
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b586 : ¬ v 586 := u3x0 h.g36.c3156 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b557 : ¬ v 557 := u3x0 h.g33.c2851 (neg2 b275) b33
  have b613 : ¬ v 613 := u3x0 h.g39.c3445 (neg2 b275) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b585 : ¬ v 585 := u3x0 h.g36.c3148 (neg2 b275) b33
  have b512 : v 512 := u5x2 h.g29.c2586 b33 b511 b513 b514
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b63 : v 63 := u2x1 h.g29.c2578 (neg2 b512)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b556 : ¬ v 556 := u3x0 h.g32.c2847 (neg2 b63) b37
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b88 : ¬ v 88 := u5x0 h.g32.c2825 b555 b556 b557 b558
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b102 : ¬ v 102 := u5x0 h.g38.c3419 b611 b612 b613 b614
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  exact u6x6 h.g14.c1208 b9 b245 b246 b247 b248 b249

theorem d4102 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 275 ∨ v 479 ∨ v 551 ∨ v 28 ∨ ¬ v 323 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b479 : ¬ v 479 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b480 : v 480 := u5x2 h.g28.c2460 b25 b479 b481 b482
  have b553 : ¬ v 553 := u3x0 h.g32.c2810 (neg2 b275) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b62 : v 62 := u2x1 h.g28.c2452 (neg2 b480)
  have b552 : v 552 := u5x2 h.g32.c2784 (neg2 b87) b551 b553 b554
  exact u3x3 h.g32.c2805 (neg2 b552) (neg2 b62) b28

theorem d4103 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 28 ∨ v 37 ∨ ¬ v 35 ∨ v 390 ∨ v 510 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 87 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b25 : v 25 := u7x0 (d4102 v h) (neg2 b275) b479 b551 b28 (neg2 b323) (neg2 b87)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b512 : v 512 := u5x2 h.g29.c2586 b33 b511 b513 b514
  have b379 : ¬ v 379 := u8x1 (d4101 v h) b33 (neg2 b275) (neg2 b371) b37 b510 (neg2 b323) b9
  have b63 : v 63 := u2x1 h.g29.c2578 (neg2 b512)
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4104 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 69 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4105 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 398 ∨ v 510 ∨ v 551 ∨ v 28 ∨ v 37 ∨ ¬ v 35 ∨ ¬ v 323 ∨ v 59 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inl z))
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b25 : v 25 := u7x0 (d4102 v h) (neg2 b275) b479 b551 b28 (neg2 b323) (neg2 b87)
  have b33 : v 33 := u8x0 (d4101 v h) (neg2 b379) (neg2 b275) (neg2 b371) b37 b510 (neg2 b323) b9
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d4106 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 69 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4107 (v : Nat → Prop) (h : Inputs v) : v 510 ∨ v 28 ∨ ¬ v 35 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 87 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b510 : ¬ v 510 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b390 : v 390 := u11x4 (d4103 v h) b59 b28 b37 (neg2 b35) b510 (neg2 b323) b5 b9 (neg2 b87) (neg2 b172)
  have b398 : v 398 := u12x1 (d4105 v h) (neg2 b379) b510 b551 b28 b37 (neg2 b35) (neg2 b323) b59 b9 (neg2 b27) (neg2 b87)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d4108 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 35 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 87 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b510 : v 510 := u9x0 (d4107 v h) b28 (neg2 b35) (neg2 b323) b5 b9 (neg2 b87) (neg2 b29) (neg2 b172)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b33 : v 33 := u3x2 h.g29.c2569 (neg2 b510) (neg2 b323)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b275 : ¬ v 275 := u7x1 (d4102 v h) b25 b479 b551 b28 (neg2 b323) (neg2 b87)
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d4109 (v : Nat → Prop) (h : Inputs v) : ¬ v 510 ∨ ¬ v 28 ∨ ¬ v 35 ∨ ¬ v 323 ∨ v 395 ∨ v 479 ∨ v 396 ∨ v 388 ∨ v 387 ∨ v 523 ∨ v 5 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b395 : ¬ v 395 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b479 : ¬ v 479 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b388 : ¬ v 388 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b523 : ¬ v 523 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : ¬ v 36 := u4x3 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b35)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b33 : v 33 := u3x2 h.g29.c2569 (neg2 b510) (neg2 b323)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b480 : v 480 := u5x2 h.g28.c2460 b25 b479 b481 b482
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b62 : v 62 := u2x1 h.g28.c2452 (neg2 b480)
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b524 : ¬ v 524 := u2x0 h.g30.c2612 (neg2 b62)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b526 : v 526 := u5x4 h.g30.c2619 b36 b523 b524 b525
  have b52 : ¬ v 52 := u4x3 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b51)
  exact u2x2 h.g30.c2618 (neg2 b526) b52

theorem d4110 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 510 ∨ v 507 ∨ v 36 ∨ v 37 ∨ ¬ v 35 ∨ ¬ v 323 ∨ ¬ v 379 ∨ ¬ v 371 ∨ v 9 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b397 : v 397 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b33 : v 33 := u8x0 (d4101 v h) (neg2 b379) (neg2 b275) (neg2 b371) b37 b510 (neg2 b323) b9
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b480 : v 480 := u5x2 h.g28.c2460 b25 b479 b481 b482
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  exact u2x2 h.g28.c2452 (neg2 b480) b62

theorem d4111 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 87 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b28 : v 28 := u8x0 (d4108 v h) (neg2 b35) (neg2 b323) b5 b9 (neg2 b87) (neg2 b29) (neg2 b172)
  have b36 : ¬ v 36 := u4x3 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b35)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b510 : ¬ v 510 := u14x0 (d4109 v h) (neg2 b28) (neg2 b35) (neg2 b323) b395 b479 b396 b388 b387 b523 b5 b9 (neg2 b27) (neg2 b29)
  have b397 : ¬ v 397 := u11x0 (d4110 v h) b510 b507 b36 b37 (neg2 b35) (neg2 b323) (neg2 b379) (neg2 b371) b9 (neg2 b27)
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b33 : v 33 := u8x0 (d4101 v h) (neg2 b379) (neg2 b275) (neg2 b371) b37 b510 (neg2 b323) b9
  have b44 : ¬ v 44 := u4x3 h.g5.c462 (neg2 b27) (neg2 b28) (neg2 b43)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b480 : v 480 := u5x2 h.g28.c2460 b25 b479 b481 b482
  have b524 : v 524 := u5x2 h.g30.c2619 b36 b523 b525 b526
  have b62 : v 62 := u2x1 h.g28.c2452 (neg2 b480)
  exact u2x2 h.g30.c2612 (neg2 b524) (neg2 b62)

theorem d4112 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 33 ∨ v 525 ∨ v 457 ∨ ¬ v 275 ∨ v 458 ∨ v 526 ∨ ¬ v 28 ∨ ¬ v 323 ∨ v 69 ∨ ¬ v 27 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b456 : ¬ v 456 := u2x0 h.g26.c2349 (neg2 b62)
  have b524 : ¬ v 524 := u2x0 h.g30.c2612 (neg2 b62)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b19 : ¬ v 19 := u4x0 h.g3.c322 (neg2 b20) (neg2 b27) (neg2 b28)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  exact u7x7 (d4086 v h) b17 (neg2 b323) b547 (neg2 b275) b447 b19 (neg2 b86)

theorem d4113 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 7 ∨ v 45 ∨ v 457 ∨ ¬ v 43 ∨ ¬ v 275 ∨ v 458 ∨ v 526 ∨ ¬ v 28 ∨ ¬ v 323 ∨ v 69 ∨ ¬ v 27 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b561 : ¬ v 561 := u1x0 h.g33.c2892 
  have b589 : ¬ v 589 := u1x0 h.g36.c3189 
  have b617 : ¬ v 617 := u1x0 h.g39.c3486 
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b44 : ¬ v 44 := u4x3 h.g5.c462 (neg2 b27) (neg2 b28) (neg2 b43)
  have b587 : ¬ v 587 := u3x0 h.g36.c3175 (neg2 b378) b44
  have b615 : ¬ v 615 := u3x0 h.g39.c3472 (neg2 b378) b44
  have b559 : ¬ v 559 := u3x0 h.g33.c2878 (neg2 b378) b44
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b62 : ¬ v 62 := u12x0 (d4112 v h) (neg2 b33) b525 b457 (neg2 b275) b458 b526 (neg2 b28) (neg2 b323) b69 (neg2 b27) (neg2 b172)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b25 : v 25 := u5x0 h.g28.c2460 b479 b480 b481 b482
  have b1 : ¬ v 1 := u4x0 h.g0.c59 (neg2 b7) (neg2 b25) (neg2 b28)
  have b36 : ¬ v 36 := u4x3 h.g5.c423 (neg2 b25) (neg2 b28) (neg2 b33)
  have b41 : ¬ v 41 := u4x2 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b43)
  have b524 : v 524 := u5x2 h.g30.c2619 b36 b523 b525 b526
  have b618 : ¬ v 618 := u3x0 h.g39.c3495 (neg2 b323) b41
  have b562 : ¬ v 562 := u3x0 h.g33.c2901 (neg2 b323) b41
  have b590 : ¬ v 590 := u3x0 h.g36.c3198 (neg2 b323) b41
  have b63 : v 63 := u2x1 h.g30.c2611 (neg2 b524)
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b276 : ¬ v 276 := u2x0 h.g15.c1294 (neg2 b63)
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b89 : ¬ v 89 := u5x0 h.g33.c2866 b559 b560 b561 b562
  have b96 : ¬ v 96 := u5x0 h.g36.c3163 b587 b588 b589 b590
  have b103 : ¬ v 103 := u5x0 h.g39.c3460 b615 b616 b617 b618
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d4114 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 510 ∨ ¬ v 28 ∨ v 35 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b398 : v 398 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g5.c495 (neg2 b28) (neg2 b29) (neg2 b53)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b287 : ¬ v 287 := u2x1 h.g23.c2088 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b44 : ¬ v 44 := u4x3 h.g5.c462 (neg2 b27) (neg2 b28) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b33 : ¬ v 33 := u13x0 (d4113 v h) (neg2 b7) b45 b457 (neg2 b43) (neg2 b275) b458 b526 (neg2 b28) (neg2 b323) b69 (neg2 b27) (neg2 b172)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b37 : v 37 := u8x4 (d4101 v h) b33 (neg2 b379) (neg2 b275) (neg2 b371) b510 (neg2 b323) b9
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b36 : ¬ v 36 := u4x2 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b37)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b62 : ¬ v 62 := u3x1 h.g29.c2556 (neg2 b508) b36
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b17 : v 17 := u5x0 h.g26.c2334 b447 b448 b449 b450
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b25 : v 25 := u5x0 h.g28.c2460 b479 b480 b481 b482
  exact u4x4 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b25) (neg2 b28)

theorem d4115 (v : Nat → Prop) (h : Inputs v) : v 510 ∨ ¬ v 28 ∨ v 35 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b510 : ¬ v 510 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b398 : ¬ v 398 := u10x0 (d4114 v h) b510 (neg2 b28) b35 (neg2 b323) b5 b9 (neg2 b27) (neg2 b29) (neg2 b172)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g5.c467 (neg2 b28) (neg2 b29) (neg2 b45)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b457 : ¬ v 457 := u2x0 h.g27.c2352 b44
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b17 : v 17 := u5x0 h.g26.c2334 b447 b448 b449 b450
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b52 : ¬ v 52 := u4x3 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b51)
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b25 : ¬ v 25 := u4x2 h.g3.c311 (neg2 b17) (neg2 b20) (neg2 b28)
  have b480 : v 480 := u5x2 h.g28.c2460 b25 b479 b481 b482
  have b62 : v 62 := u2x1 h.g28.c2452 (neg2 b480)
  have b33 : ¬ v 33 := u12x1 (d4112 v h) (neg2 b62) b525 b457 (neg2 b275) b458 b526 (neg2 b28) (neg2 b323) b69 (neg2 b27) (neg2 b172)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b37 : v 37 := u8x4 (d4101 v h) b33 (neg2 b379) (neg2 b275) (neg2 b371) b510 (neg2 b323) b9
  exact u4x4 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36) (neg2 b37)

theorem d4116 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 35 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b372 : ¬ v 372 := u3x0 h.g23.c2041 (neg2 b377) b5
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b510 : v 510 := u9x0 (d4115 v h) (neg2 b28) b35 (neg2 b323) b5 b9 (neg2 b27) (neg2 b29) (neg2 b172)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b335 : ¬ v 335 := u3x1 h.g29.c2571 (neg2 b510) b35
  have b33 : v 33 := u3x2 h.g29.c2569 (neg2 b510) (neg2 b323)
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b52 : ¬ v 52 := u4x3 h.g5.c490 (neg2 b27) (neg2 b28) (neg2 b51)
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b62 : ¬ v 62 := u12x0 (d4112 v h) (neg2 b33) b525 b457 (neg2 b275) b458 b526 (neg2 b28) (neg2 b323) b69 (neg2 b27) (neg2 b172)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b25 : v 25 := u5x0 h.g28.c2460 b479 b480 b481 b482
  have b36 : ¬ v 36 := u4x3 h.g5.c423 (neg2 b25) (neg2 b28) (neg2 b33)
  have b524 : v 524 := u5x2 h.g30.c2619 b36 b523 b525 b526
  have b63 : v 63 := u2x1 h.g30.c2611 (neg2 b524)
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b460 : ¬ v 460 := u2x0 h.g27.c2360 (neg2 b63)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b21 : v 21 := u5x0 h.g27.c2367 b459 b460 b461 b462
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  exact u7x7 (d4086 v h) b17 (neg2 b323) b547 (neg2 b275) b447 b19 (neg2 b86)

theorem d4117 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 565 ∨ v 593 ∨ v 621 ∨ v 49 ∨ v 53 ∨ ¬ v 323 ∨ v 69 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b565 : ¬ v 565 := fun z => rejected (Or.inr (Or.inl z))
  have b593 : ¬ v 593 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b621 : ¬ v 621 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b566 : ¬ v 566 := u1x0 h.g33.c2942 
  have b594 : ¬ v 594 := u1x0 h.g37.c3239 
  have b622 : ¬ v 622 := u1x0 h.g40.c3536 
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b563 : ¬ v 563 := u3x0 h.g33.c2921 (neg2 b379) b53
  have b591 : ¬ v 591 := u3x0 h.g36.c3218 (neg2 b379) b53
  have b619 : ¬ v 619 := u3x0 h.g39.c3515 (neg2 b379) b53
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b324 : ¬ v 324 := u2x0 h.g19.c1666 (neg2 b63)
  have b564 : ¬ v 564 := u3x0 h.g33.c2930 (neg2 b63) b53
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b90 : ¬ v 90 := u5x0 h.g33.c2908 b563 b564 b565 b566
  have b97 : ¬ v 97 := u5x0 h.g36.c3205 b591 b592 b593 b594
  have b104 : ¬ v 104 := u5x0 h.g39.c3502 b619 b620 b621 b622
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  exact u6x6 h.g18.c1660 (neg2 b323) b324 b325 b326 b327 b328

theorem d4118 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 445 ∨ v 278 ∨ v 590 ∨ v 618 ∨ v 615 ∨ v 587 ∨ v 41 ∨ v 43 ∨ v 49 ∨ v 446 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b590 : ¬ v 590 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b618 : ¬ v 618 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b617 : ¬ v 617 := u1x0 h.g39.c3486 
  have b589 : ¬ v 589 := u1x0 h.g36.c3189 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b276 : ¬ v 276 := u3x0 h.g15.c1303 (neg2 b77) b49
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b103 : ¬ v 103 := u5x0 h.g39.c3460 b615 b616 b617 b618
  have b96 : ¬ v 96 := u5x0 h.g36.c3163 b587 b588 b589 b590
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d4119 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ ¬ v 25 ∨ ¬ v 275 ∨ v 507 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b390 : v 390 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b372 : ¬ v 372 := u3x0 h.g23.c2041 (neg2 b377) b5
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b53 : ¬ v 53 := u4x3 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51)
  have b49 : ¬ v 49 := u4x2 h.g5.c478 (neg2 b25) (neg2 b27) (neg2 b51)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b565 : ¬ v 565 := u3x0 h.g33.c2934 (neg2 b275) b49
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b299 : ¬ v 299 := u2x1 h.g23.c2110 (neg2 b397)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b41 : ¬ v 41 := u4x2 h.g5.c452 (neg2 b25) (neg2 b29) (neg2 b45)
  have b89 : ¬ v 89 := u3x1 h.g10.c903 (neg2 b172) b43
  have b587 : ¬ v 587 := u3x0 h.g36.c3174 (neg2 b377) b43
  have b615 : ¬ v 615 := u3x0 h.g39.c3471 (neg2 b377) b43
  have b618 : ¬ v 618 := u3x0 h.g39.c3495 (neg2 b323) b41
  have b590 : ¬ v 590 := u3x0 h.g36.c3198 (neg2 b323) b41
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b63 : ¬ v 63 := u9x0 (d4117 v h) b565 b593 b621 b49 b53 (neg2 b323) b69 (neg2 b172)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b287 : ¬ v 287 := u3x1 h.g23.c2058 (neg2 b374) b5
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b68 : ¬ v 68 := u12x0 (d4118 v h) b445 b278 b590 b618 b615 b587 b41 b43 b49 b446 (neg2 b275)
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  have b61 : ¬ v 61 := u2x1 h.g7.c602 (neg2 b67)
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b82 : v 82 := u2x1 h.g14.c1279 b76
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  exact u2x2 h.g26.c2290 (neg2 b443) (neg2 b82)

theorem d4120 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 49 ∨ v 590 ∨ v 562 ∨ v 618 ∨ v 615 ∨ v 559 ∨ v 587 ∨ v 41 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b590 : ¬ v 590 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b562 : ¬ v 562 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b618 : ¬ v 618 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b561 : ¬ v 561 := u1x0 h.g33.c2892 
  have b589 : ¬ v 589 := u1x0 h.g36.c3189 
  have b617 : ¬ v 617 := u1x0 h.g39.c3486 
  have b64 : ¬ v 64 := u2x1 h.g7.c605 (neg2 b67)
  have b65 : ¬ v 65 := u2x1 h.g7.c606 (neg2 b67)
  have b66 : ¬ v 66 := u2x1 h.g7.c607 (neg2 b67)
  have b76 : ¬ v 76 := u3x1 h.g7.c612 (neg2 b67) b41
  have b77 : ¬ v 77 := u3x1 h.g7.c613 (neg2 b67) b49
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b276 : ¬ v 276 := u2x0 h.g14.c1289 b76
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b89 : ¬ v 89 := u5x0 h.g33.c2866 b559 b560 b561 b562
  have b96 : ¬ v 96 := u5x0 h.g36.c3163 b587 b588 b589 b590
  have b103 : ¬ v 103 := u5x0 h.g39.c3460 b615 b616 b617 b618
  have b277 : ¬ v 277 := u3x0 h.g15.c1311 (neg2 b83) b49
  have b278 : ¬ v 278 := u2x0 h.g15.c1312 b89
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u6x6 h.g14.c1288 (neg2 b275) b276 b277 b278 b279 b280

theorem d4121 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 324 ∨ v 325 ∨ v 337 ∨ v 443 ∨ v 593 ∨ v 591 ∨ v 49 ∨ v 51 ∨ v 615 ∨ v 41 ∨ v 45 ∨ v 445 ∨ v 35 ∨ ¬ v 323 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b280 : v 280 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b593 : ¬ v 593 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b617 : ¬ v 617 := u1x0 h.g39.c3486 
  have b594 : ¬ v 594 := u1x0 h.g37.c3239 
  have b90 : ¬ v 90 := u3x1 h.g10.c904 (neg2 b172) b51
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b618 : ¬ v 618 := u3x0 h.g39.c3495 (neg2 b323) b41
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g41.c3878 (neg2 b172)
  have b240 : ¬ v 240 := u2x1 h.g41.c3877 (neg2 b172)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b104 : ¬ v 104 := u3x1 h.g15.c1332 (neg2 b280) b49
  have b244 : ¬ v 244 := u3x0 h.g13.c1193 (neg2 b103) b45
  have b328 : ¬ v 328 := u3x0 h.g19.c1704 (neg2 b103) b41
  have b616 : v 616 := u5x2 h.g39.c3460 (neg2 b103) b615 b617 b618
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b327 : v 327 := u6x4 h.g18.c1660 (neg2 b323) b324 b325 b326 b328
  have b66 : v 66 := u2x1 h.g39.c3476 (neg2 b616)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b592 : v 592 := u5x2 h.g36.c3205 (neg2 b97) b591 b593 b594
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b61 : ¬ v 61 := u3x1 h.g36.c3225 (neg2 b592) b51
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4122 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 324 ∨ v 325 ∨ v 337 ∨ v 443 ∨ v 621 ∨ v 619 ∨ v 49 ∨ v 51 ∨ v 587 ∨ v 41 ∨ v 45 ∨ v 445 ∨ v 35 ∨ ¬ v 323 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b279 : v 279 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b621 : ¬ v 621 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b589 : ¬ v 589 := u1x0 h.g36.c3189 
  have b622 : ¬ v 622 := u1x0 h.g40.c3536 
  have b90 : ¬ v 90 := u3x1 h.g10.c904 (neg2 b172) b51
  have b338 : ¬ v 338 := u2x0 h.g20.c1774 b90
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b590 : ¬ v 590 := u3x0 h.g36.c3198 (neg2 b323) b41
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g41.c3878 (neg2 b172)
  have b240 : ¬ v 240 := u2x1 h.g41.c3877 (neg2 b172)
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b97 : ¬ v 97 := u3x1 h.g15.c1325 (neg2 b279) b49
  have b327 : ¬ v 327 := u3x0 h.g19.c1697 (neg2 b96) b41
  have b243 : ¬ v 243 := u3x0 h.g13.c1186 (neg2 b96) b45
  have b588 : v 588 := u5x2 h.g36.c3163 (neg2 b96) b587 b589 b590
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b328 : v 328 := u6x5 h.g18.c1660 (neg2 b323) b324 b325 b326 b327
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b65 : v 65 := u2x1 h.g36.c3179 (neg2 b588)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b620 : v 620 := u5x2 h.g39.c3502 (neg2 b104) b619 b621 b622
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b61 : ¬ v 61 := u3x1 h.g39.c3522 (neg2 b620) b51
  have b335 : ¬ v 335 := u6x0 h.g19.c1750 b336 b337 b338 b339 b340
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4123 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 323 ∨ v 5 ∨ v 9 ∨ ¬ v 87 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b561 : ¬ v 561 := u1x0 h.g33.c2892 
  have b622 : ¬ v 622 := u1x0 h.g40.c3536 
  have b594 : ¬ v 594 := u1x0 h.g37.c3239 
  have b356 : ¬ v 356 := u1x0 h.g21.c1910 
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b35 : ¬ v 35 := u7x0 (d4111 v h) (neg2 b323) b5 b9 (neg2 b87) (neg2 b29) (neg2 b172)
  have b28 : ¬ v 28 := u8x0 (d4116 v h) b35 (neg2 b323) b5 b9 (neg2 b27) (neg2 b29) (neg2 b172)
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b372 : ¬ v 372 := u3x0 h.g23.c2041 (neg2 b377) b5
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b25 : v 25 := u7x0 (d4102 v h) (neg2 b275) b479 b551 b28 (neg2 b323) (neg2 b87)
  have b390 : ¬ v 390 := u10x0 (d4119 v h) (neg2 b25) (neg2 b275) b507 (neg2 b323) b5 b9 (neg2 b27) (neg2 b29) (neg2 b172)
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b287 : ¬ v 287 := u2x1 h.g23.c2088 (neg2 b389)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g5.c450 (neg2 b25) (neg2 b27) (neg2 b43)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b587 : ¬ v 587 := u3x0 h.g36.c3176 (neg2 b379) b45
  have b559 : ¬ v 559 := u3x0 h.g33.c2879 (neg2 b379) b45
  have b615 : ¬ v 615 := u3x0 h.g39.c3473 (neg2 b379) b45
  have b618 : ¬ v 618 := u3x0 h.g39.c3495 (neg2 b323) b41
  have b562 : ¬ v 562 := u3x0 h.g33.c2901 (neg2 b323) b41
  have b590 : ¬ v 590 := u3x0 h.g36.c3198 (neg2 b323) b41
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g5.c480 (neg2 b25) (neg2 b29) (neg2 b53)
  have b619 : ¬ v 619 := u3x0 h.g39.c3513 (neg2 b377) b51
  have b591 : ¬ v 591 := u3x0 h.g36.c3216 (neg2 b377) b51
  have b621 : ¬ v 621 := u3x0 h.g40.c3528 (neg2 b275) b49
  have b593 : ¬ v 593 := u3x0 h.g37.c3231 (neg2 b275) b49
  have b67 : ¬ v 67 := u10x0 (d4120 v h) b49 b590 b562 b618 b615 b559 b587 b41 (neg2 b275)
  have b68 : v 68 := u5x1 h.g7.c598 b67 b69 b70 b71
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b83 : ¬ v 83 := u3x1 h.g7.c621 (neg2 b68) b49
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b324 : ¬ v 324 := u3x0 h.g19.c1675 (neg2 b76) b41
  have b276 : ¬ v 276 := u3x0 h.g15.c1303 (neg2 b77) b49
  have b280 : ¬ v 280 := u16x0 (d4121 v h) b324 b325 b337 b443 b593 b591 b49 b51 b615 b41 b45 b445 b35 (neg2 b323) (neg2 b172)
  have b279 : ¬ v 279 := u16x0 (d4122 v h) b324 b325 b337 b443 b621 b619 b49 b51 b587 b41 b45 b445 b35 (neg2 b323) (neg2 b172)
  have b278 : v 278 := u6x3 h.g14.c1288 (neg2 b275) b276 b277 b279 b280
  have b89 : v 89 := u2x1 h.g15.c1312 (neg2 b278)
  have b17 : v 17 := u3x2 h.g15.c1315 (neg2 b278) (neg2 b86)
  have b560 : v 560 := u5x2 h.g33.c2866 (neg2 b89) b559 b561 b562
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b64 : v 64 := u2x1 h.g33.c2882 (neg2 b560)
  have b63 : ¬ v 63 := u3x1 h.g33.c2888 (neg2 b560) b45
  have b354 : ¬ v 354 := u2x0 h.g21.c1892 (neg2 b64)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b549 : ¬ v 549 := u3x0 h.g32.c2773 (neg2 b299) b21
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b104 : ¬ v 104 := u5x0 h.g39.c3502 b619 b620 b621 b622
  have b97 : ¬ v 97 := u5x0 h.g36.c3205 b591 b592 b593 b594
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b357 : ¬ v 357 := u2x0 h.g21.c1917 b97
  exact u6x6 h.g21.c1885 (neg2 b353) b354 b355 b356 b357 b358

theorem d4124 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 395 ∨ v 396 ∨ v 388 ∨ v 387 ∨ v 5 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b395 : ¬ v 395 := fun z => rejected (Or.inr (Or.inl z))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b388 : ¬ v 388 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b390 : v 390 := u5x4 h.g23.c2093 b5 b387 b388 b389
  have b398 : v 398 := u5x4 h.g24.c2115 b9 b395 b396 b397
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d4125 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 9 ∨ ¬ v 87 ∨ ¬ v 29 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b84 : ¬ v 84 := u3x1 h.g10.c899 (neg2 b172) b5
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b379 : v 379 := u3x0 (d4106 v h) b69 (neg2 b172)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b275 : v 275 := u9x0 (d4124 v h) b395 b396 b388 b387 b5 b9 (neg2 b27) (neg2 b29)
  have b323 : v 323 := u9x0 (d4099 v h) b5 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  exact u7x7 (d4123 v h) (neg2 b275) (neg2 b323) b5 b9 (neg2 b87) (neg2 b29) (neg2 b172)

theorem d4131 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 25 ∨ v 510 ∨ ¬ v 371 ∨ ¬ v 379 ∨ ¬ v 275 ∨ ¬ v 323 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b510 : ¬ v 510 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  exact u8x8 (d4101 v h) b33 (neg2 b379) (neg2 b275) (neg2 b371) b37 b510 (neg2 b323) b9

theorem d4138 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 371 ∨ ¬ v 379 ∨ ¬ v 275 ∨ ¬ v 25 ∨ v 9 ∨ ¬ v 27 ∨ ¬ v 323 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b510 : v 510 := u10x2 (d4131 v h) (neg2 b35) (neg2 b25) (neg2 b371) (neg2 b379) (neg2 b275) (neg2 b323) b9 (neg2 b27) (neg2 b29)
  exact u3x3 h.g29.c2569 (neg2 b510) (neg2 b323) b33

theorem d4151 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 548 ∨ v 19 ∨ v 21 ∨ v 460 ∨ ¬ v 58 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b549 : ¬ v 549 := u3x0 h.g32.c2773 (neg2 b299) b21
  have b462 : v 462 := u5x4 h.g27.c2367 b21 b459 b460 b461
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  have b335 : v 335 := u2x1 h.g27.c2364 (neg2 b462)
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d4152 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 585 ∨ v 613 ∨ v 614 ∨ v 586 ∨ ¬ v 63 ∨ ¬ v 58 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b585 : ¬ v 585 := fun z => rejected (Or.inr (Or.inl z))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b611 : ¬ v 611 := u2x0 h.g38.c3421 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b242 : ¬ v 242 := u2x0 (d4100 v h) (neg2 b172)
  have b241 : ¬ v 241 := u2x1 h.g41.c3878 (neg2 b172)
  have b240 : ¬ v 240 := u2x1 h.g41.c3877 (neg2 b172)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b102 : ¬ v 102 := u5x0 h.g38.c3419 b611 b612 b613 b614
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d4161 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 209 ∨ v 208 ∨ v 205 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d4164 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 554 ∨ v 552 ∨ ¬ v 293 ∨ ¬ v 378 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b553 : ¬ v 553 := u3x0 h.g32.c2813 (neg2 b293) b28
  exact u5x5 h.g32.c2784 (neg2 b87) b551 b552 b553 b554

theorem d4167 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 612 ∨ v 614 ∨ ¬ v 293 ∨ ¬ v 378 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b611 : ¬ v 611 := u3x0 h.g39.c3431 (neg2 b378) b36
  have b613 : ¬ v 613 := u3x0 h.g39.c3448 (neg2 b293) b36
  exact u5x5 h.g38.c3419 (neg2 b102) b611 b612 b613 b614

theorem d4169 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 460 ∨ v 548 ∨ v 19 ∨ ¬ v 86 ∨ v 550 ∨ v 21 ∨ v 462 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b549 : ¬ v 549 := u3x0 h.g32.c2773 (neg2 b299) b21
  have b459 : v 459 := u5x1 h.g27.c2367 b21 b460 b461 b462
  have b547 : v 547 := u5x1 h.g31.c2743 (neg2 b86) b548 b549 b550
  have b377 : v 377 := u2x1 h.g27.c2357 (neg2 b459)
  exact u3x3 h.g31.c2754 (neg2 b547) (neg2 b377) b19

theorem d4176 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 81 ∨ v 39 ∨ ¬ v 95 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b583 : ¬ v 583 := u2x0 h.g35.c3128 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b507 : ¬ v 507 := u2x0 h.g29.c2541 (neg2 b81)
  have b509 : ¬ v 509 := u3x0 h.g29.c2567 (neg2 b317) b40
  have b585 : ¬ v 585 := u3x0 h.g36.c3154 (neg2 b317) b40
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b586 : v 586 := u5x4 h.g35.c3122 (neg2 b95) b583 b584 b585
  have b359 : ¬ v 359 := u3x1 h.g29.c2574 (neg2 b510) b39
  exact u2x2 h.g36.c3155 (neg2 b586) b359

theorem d4189 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 518 ∨ v 34 ∨ ¬ v 18 ∨ v 514 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b371 : v 371 := u2x0 h.g22.c2028 (neg2 b81)
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d4217 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 86 ∨ v 336 ∨ ¬ v 335 ∨ v 340 ∨ v 337 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b338 : ¬ v 338 := u3x0 h.g20.c1777 (neg2 b86) b19
  exact u6x6 h.g19.c1750 (neg2 b335) b336 b337 b338 b339 b340

theorem d4225 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 86 ∨ v 548 ∨ ¬ v 347 ∨ ¬ v 299 ∨ v 547 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b549 : ¬ v 549 := u3x0 h.g32.c2773 (neg2 b299) b21
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  exact u5x5 h.g31.c2743 (neg2 b86) b547 b548 b549 b550

theorem d4228 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 170 ∨ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr z))
  have b174 : ¬ v 174 := u2x0 h.g42.c3895 (neg2 b241)
  exact u4x4 (d4073 v h) (neg2 b241) b174 b171 b170

theorem d4229 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 172 ∨ v 170 ∨ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u2x0 h.g41.c3887 (neg2 b242)
  have b174 : ¬ v 174 := u2x0 h.g42.c3896 (neg2 b242)
  exact u5x5 h.g10.c874 b170 b171 b172 b173 b174

theorem d4230 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 172 ∨ v 35 ∨ v 170 ∨ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b174 : ¬ v 174 := u2x0 h.g42.c3897 (neg2 b243)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  exact u5x5 h.g10.c874 b170 b171 b172 b173 b174

theorem d4233 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 242 ∨ v 614 ∨ v 586 ∨ v 241 ∨ v 240 ∨ ¬ v 299 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b611 : ¬ v 611 := u2x0 h.g38.c3425 (neg2 b81)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b583 : ¬ v 583 := u2x0 h.g35.c3128 (neg2 b81)
  have b613 : ¬ v 613 := u3x0 h.g39.c3449 (neg2 b299) b37
  have b585 : ¬ v 585 := u3x0 h.g36.c3152 (neg2 b299) b37
  have b102 : ¬ v 102 := u5x0 h.g38.c3419 b611 b612 b613 b614
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d4235 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 170 ∨ v 171 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr z))
  have b172 : ¬ v 172 := u2x1 (d4100 v h) (neg2 b242)
  exact u4x4 (d4229 v h) (neg2 b242) b172 b170 b171

theorem d4236 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 310 ∨ v 309 ∨ v 306 ∨ v 307 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b308 : ¬ v 308 := u1x0 h.g17.c1538 
  exact u6x6 h.g17.c1513 (neg2 b305) b306 b307 b308 b309 b310

theorem d4237 (v : Nat → Prop) (h : Inputs v) : v 314 ∨ ¬ v 311 ∨ v 312 ∨ v 316 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b314 : ¬ v 314 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b315 : ¬ v 315 := u1x0 h.g18.c1591 
  exact u6x6 h.g17.c1559 (neg2 b311) b312 b313 b314 b315 b316

theorem d4238 (v : Nat → Prop) (h : Inputs v) : v 320 ∨ v 321 ∨ v 319 ∨ v 318 ∨ ¬ v 317 := by
  apply Classical.byContradiction
  intro rejected
  have b320 : ¬ v 320 := fun z => rejected (Or.inl z)
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b322 : ¬ v 322 := u1x0 h.g18.c1644 
  exact u6x6 h.g18.c1605 (neg2 b317) b318 b319 b320 b321 b322

theorem d4239 (v : Nat → Prop) (h : Inputs v) : v 358 ∨ ¬ v 353 ∨ v 357 ∨ v 354 ∨ v 355 := by
  apply Classical.byContradiction
  intro rejected
  have b358 : ¬ v 358 := fun z => rejected (Or.inl z)
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b356 : ¬ v 356 := u1x0 h.g21.c1910 
  exact u6x6 h.g21.c1885 (neg2 b353) b354 b355 b356 b357 b358

theorem d4240 (v : Nat → Prop) (h : Inputs v) : v 362 ∨ ¬ v 359 ∨ v 364 ∨ v 361 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b362 : ¬ v 362 := fun z => rejected (Or.inl z)
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b363 : ¬ v 363 := u1x0 h.g22.c1963 
  exact u6x6 h.g22.c1931 (neg2 b359) b360 b361 b362 b363 b364

theorem d4241 (v : Nat → Prop) (h : Inputs v) : v 368 ∨ ¬ v 365 ∨ v 369 ∨ v 366 ∨ v 367 := by
  apply Classical.byContradiction
  intro rejected
  have b368 : ¬ v 368 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b370 : ¬ v 370 := u1x0 h.g22.c2016 
  exact u6x6 h.g22.c1977 (neg2 b365) b366 b367 b368 b369 b370

theorem d4242 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 562 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b562 : ¬ v 562 := fun z => rejected (Or.inr (Or.inl z))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b561 : ¬ v 561 := u1x0 h.g33.c2892 
  exact u5x5 h.g33.c2866 (neg2 b89) b559 b560 b561 b562

theorem d4243 (v : Nat → Prop) (h : Inputs v) : v 565 ∨ ¬ v 90 ∨ v 563 ∨ v 564 := by
  apply Classical.byContradiction
  intro rejected
  have b565 : ¬ v 565 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b566 : ¬ v 566 := u1x0 h.g33.c2942 
  exact u5x5 h.g33.c2908 (neg2 b90) b563 b564 b565 b566

theorem d4244 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 588 ∨ v 587 ∨ v 590 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inl z))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b590 : ¬ v 590 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b589 : ¬ v 589 := u1x0 h.g36.c3189 
  exact u5x5 h.g36.c3163 (neg2 b96) b587 b588 b589 b590

theorem d4245 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ v 593 ∨ v 591 ∨ v 592 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b593 : ¬ v 593 := fun z => rejected (Or.inr (Or.inl z))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b594 : ¬ v 594 := u1x0 h.g37.c3239 
  exact u5x5 h.g36.c3205 (neg2 b97) b591 b592 b593 b594

theorem d4246 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ v 618 ∨ v 615 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b618 : ¬ v 618 := fun z => rejected (Or.inr (Or.inl z))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b617 : ¬ v 617 := u1x0 h.g39.c3486 
  exact u5x5 h.g39.c3460 (neg2 b103) b615 b616 b617 b618

theorem d4247 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 621 ∨ v 619 ∨ v 620 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b621 : ¬ v 621 := fun z => rejected (Or.inr (Or.inl z))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b622 : ¬ v 622 := u1x0 h.g40.c3536 
  exact u5x5 h.g39.c3502 (neg2 b104) b619 b620 b621 b622

theorem d4275 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 508 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d4284 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 377 ∨ v 40 ∨ v 612 ∨ v 508 ∨ ¬ v 102 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b611 : ¬ v 611 := u3x0 h.g39.c3430 (neg2 b377) b35
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b613 : ¬ v 613 := u3x0 h.g39.c3447 (neg2 b287) b35
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b365 : ¬ v 365 := u3x1 h.g29.c2575 (neg2 b510) b40
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d4285 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 377 ∨ v 40 ∨ v 612 ∨ v 508 ∨ ¬ v 102 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b507 : ¬ v 507 := u3x0 h.g29.c2546 (neg2 b377) b35
  have b611 : ¬ v 611 := u3x0 h.g39.c3430 (neg2 b377) b35
  have b510 : ¬ v 510 := u3x0 h.g29.c2571 (neg2 b335) b35
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  exact u2x2 h.g39.c3444 (neg2 b613) b317

theorem d4287 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 86 ∨ ¬ v 24 ∨ v 381 ∨ ¬ v 65 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x1 h.g33.c2955 b381
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b78 : ¬ v 78 := u2x1 h.g33.c2952 b381
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g33.c2951 b381
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b135 : ¬ v 135 := u2x0 h.g8.c744 (neg2 b65)
  have b67 : ¬ v 67 := u2x0 h.g7.c606 (neg2 b65)
  have b70 : ¬ v 70 := u2x0 h.g40.c3607 (neg2 b172)
  have b71 : ¬ v 71 := u2x0 h.g40.c3616 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b139 : ¬ v 139 := u2x0 h.g41.c3736 (neg2 b172)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : v 6 := u3x2 h.g10.c900 (neg2 b172) (neg2 b85)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b248 : v 248 := u6x4 h.g14.c1208 b9 b245 b246 b247 b249
  have b253 : v 253 := u6x4 h.g14.c1222 b10 b250 b251 b252 b254
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d4295 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 95 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 5 ∨ v 247 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 81 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d4296 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 5 ∨ v 247 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 257 ∨ v 81 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b21 : ¬ v 21 := u12x0 (d4295 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b81 (neg2 b65)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b9 : v 9 := u6x0 h.g14.c1208 b245 b246 b247 b248 b249
  have b10 : v 10 := u6x0 h.g14.c1222 b250 b251 b252 b253 b254
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d4297 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 84 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u3x2 h.g12.c1039 (neg2 b207) (neg2 b86)
  have b7 : v 7 := u3x2 h.g12.c1037 (neg2 b207) (neg2 b84)
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d4301 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 414 ∨ v 413 ∨ v 445 ∨ v 446 ∨ ¬ v 65 ∨ v 8 ∨ v 20 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b14 : v 14 := u3x2 h.g24.c2180 (neg2 b412) (neg2 b65)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d4324 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 64 ∨ ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  exact u4x4 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38) (neg2 b39)

theorem d4331 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 69 ∨ v 68 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3576 (neg2 b137)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4333 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 2 ∨ v 68 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b84 : ¬ v 84 := u3x1 h.g8.c761 (neg2 b137) b2
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  exact u2x2 h.g7.c622 (neg2 b69) b84

theorem d4336 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 476 ∨ v 345 ∨ v 297 ∨ ¬ v 101 ∨ v 344 ∨ v 296 ∨ v 378 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b341 : ¬ v 341 := u6x0 h.g20.c1795 b342 b343 b344 b345 b346
  have b293 : ¬ v 293 := u6x0 h.g16.c1423 b294 b295 b296 b297 b298
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d4340 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 244 ∨ ¬ v 209 := by
  apply Classical.byContradiction
  intro rejected
  have b352 : v 352 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b104 : v 104 := u2x1 h.g21.c1878 (neg2 b352)
  have b37 : v 37 := u3x2 h.g21.c1883 (neg2 b352) (neg2 b102)
  have b53 : v 53 := u3x2 h.g13.c1194 (neg2 b244) (neg2 b104)
  have b52 : v 52 := u3x2 h.g12.c1056 (neg2 b209) (neg2 b104)
  exact u4x4 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b52) (neg2 b53)

theorem d4341 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 244 ∨ ¬ v 209 := by
  apply Classical.byContradiction
  intro rejected
  have b304 : v 304 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b103 : v 103 := u2x1 h.g17.c1506 (neg2 b304)
  have b37 : v 37 := u3x2 h.g17.c1511 (neg2 b304) (neg2 b102)
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b44 : v 44 := u3x2 h.g12.c1055 (neg2 b209) (neg2 b103)
  exact u4x4 h.g6.c523 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d4349 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 92 ∨ v 209 ∨ ¬ v 137 ∨ v 205 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d4353 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 80 ∨ v 7 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 17 ∨ v 222 ∨ ¬ v 5 ∨ v 212 ∨ ¬ v 3 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d4372 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 59 ∨ v 135 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b139 : ¬ v 139 := u2x0 h.g41.c3736 (neg2 b172)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u5x1 h.g8.c736 b135 b137 b138 b139
  exact u2x2 h.g40.c3558 (neg2 b69) (neg2 b136)

theorem d4375 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 446 ∨ v 443 ∨ ¬ v 59 ∨ ¬ v 29 ∨ ¬ v 21 ∨ ¬ v 209 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b445 : ¬ v 445 := u4x2 h.g41.c3861 (neg2 b174) (neg2 b209) (neg2 b476)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  exact u3x3 h.g26.c2301 (neg2 b444) (neg2 b59) b17

theorem d4377 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 443 ∨ ¬ v 476 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  exact u2x2 h.g24.c2149 b376 b60

theorem d4378 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 26 ∨ v 34 ∨ v 156 ∨ v 151 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d4379 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 85 ∨ v 136 ∨ v 71 ∨ ¬ v 59 ∨ v 139 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b70 : ¬ v 70 := u5x0 (d4040 v h) b139 b136 b3 b135
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4380 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 611 ∨ v 34 ∨ v 508 ∨ v 612 ∨ v 507 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b510 : ¬ v 510 := u3x0 h.g29.c2570 (neg2 b329) b34
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g39.c3449 (neg2 b613) b37
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d4381 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 34 ∨ v 156 ∨ v 151 ∨ v 136 ∨ ¬ v 377 ∨ ¬ v 476 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b507 : ¬ v 507 := u4x3 h.g42.c3938 (neg2 b209) (neg2 b244) (neg2 b476)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b611 : ¬ v 611 := u3x0 h.g39.c3429 (neg2 b376) b34
  have b85 : v 85 := u7x0 (d4378 v h) b26 b34 b156 b151 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b329 : ¬ v 329 := u7x0 (d4380 v h) b611 b34 b508 b612 b507 (neg2 b174)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b613 : ¬ v 613 := u3x0 h.g39.c3446 (neg2 b281) b34
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  exact u2x2 h.g29.c2568 (neg2 b510) b347

theorem d4382 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 329 ∨ v 420 ∨ v 415 ∨ v 419 ∨ ¬ v 25 ∨ v 416 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b329 : ¬ v 329 := fun z => rejected (Or.inr (Or.inl z))
  have b420 : ¬ v 420 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b415 : ¬ v 415 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b419 : ¬ v 419 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b416 : ¬ v 416 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b3 : v 3 := u5x0 h.g25.c2208 b415 b416 b417 b418
  have b6 : v 6 := u5x0 h.g25.c2219 b419 b420 b421 b422
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d4383 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 18 ∨ v 34 ∨ v 508 ∨ v 612 ∨ v 604 ∨ ¬ v 443 ∨ v 507 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b603 : ¬ v 603 := u3x0 h.g38.c3348 (neg2 b377) b19
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b613 : ¬ v 613 := u3x0 h.g39.c3446 (neg2 b281) b34
  have b605 : ¬ v 605 := u3x0 h.g38.c3364 (neg2 b281) b18
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b365 : v 365 := u2x1 h.g38.c3370 (neg2 b606)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b40 : v 40 := u3x2 h.g29.c2575 (neg2 b510) (neg2 b365)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b24 : ¬ v 24 := u6x3 (d4021 v h) (neg2 b209) (neg2 b100) (neg2 b40) b241 b240
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b382 : ¬ v 382 := u3x1 h.g26.c2298 (neg2 b443) b24
  exact u2x2 h.g38.c3420 (neg2 b611) b382

theorem d4384 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 18 ∨ v 34 ∨ v 508 ∨ v 612 ∨ v 604 ∨ ¬ v 443 ∨ v 507 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b603 : ¬ v 603 := u3x0 h.g38.c3348 (neg2 b377) b19
  have b510 : ¬ v 510 := u3x0 h.g29.c2570 (neg2 b329) b34
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b611 : v 611 := u7x1 (d4380 v h) (neg2 b329) b34 b508 b612 b507 (neg2 b174)
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  have b382 : v 382 := u2x1 h.g38.c3420 (neg2 b611)
  have b317 : v 317 := u2x1 h.g38.c3362 (neg2 b605)
  have b24 : v 24 := u3x2 h.g26.c2298 (neg2 b443) (neg2 b382)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  exact u6x6 (d4021 v h) (neg2 b209) (neg2 b100) (neg2 b40) (neg2 b24) b241 b240

theorem d4385 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 443 ∨ ¬ v 476 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b32 : ¬ v 32 := u4x1 h.g5.c438 (neg2 b27) (neg2 b35) (neg2 b40)
  have b24 : ¬ v 24 := u6x3 (d4021 v h) (neg2 b209) (neg2 b100) (neg2 b40) b241 b240
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : ¬ v 382 := u3x1 h.g26.c2298 (neg2 b443) b24
  exact u2x2 h.g37.c3247 b382 b66

theorem d4386 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 40 ∨ v 611 ∨ v 583 ∨ v 555 ∨ v 10 ∨ ¬ v 8 ∨ v 384 ∨ ¬ v 26 ∨ v 391 ∨ v 383 ∨ v 251 ∨ v 246 ∨ v 33 ∨ v 392 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b556 : ¬ v 556 := u3x0 h.g32.c2843 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b613 : ¬ v 613 := u3x0 h.g39.c3449 (neg2 b299) b37
  have b557 : ¬ v 557 := u3x0 h.g33.c2855 (neg2 b299) b37
  have b585 : ¬ v 585 := u3x0 h.g36.c3152 (neg2 b299) b37
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b2 : v 2 := u5x0 h.g23.c2082 b383 b384 b385 b386
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b586 : ¬ v 586 := u3x0 h.g36.c3162 (neg2 b365) b40
  have b558 : ¬ v 558 := u3x0 h.g33.c2865 (neg2 b365) b40
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b88 : ¬ v 88 := u5x0 h.g32.c2825 b555 b556 b557 b558
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d4387 (v : Nat → Prop) (h : Inputs v) : v 475 ∨ v 478 ∨ v 477 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : ¬ v 475 := fun z => rejected (Or.inl z)
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b245 : ¬ v 245 := u2x0 h.g13.c1196 (neg2 b57)
  have b416 : ¬ v 416 := u2x0 h.g25.c2201 (neg2 b59)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b507 : ¬ v 507 := u4x3 h.g42.c3938 (neg2 b209) (neg2 b244) (neg2 b476)
  have b25 : v 25 := u3x2 h.g27.c2427 (neg2 b476) (neg2 b59)
  have b443 : v 443 := u8x2 (d4375 v h) (neg2 b476) b446 (neg2 b59) (neg2 b29) (neg2 b21) (neg2 b209) (neg2 b174)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b424 : ¬ v 424 := u2x0 h.g25.c2223 (neg2 b62)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b371 : ¬ v 371 := u3x1 h.g26.c2292 (neg2 b443) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b556 : ¬ v 556 := u3x0 h.g32.c2843 (neg2 b59) b33
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b246 : ¬ v 246 := u2x0 h.g13.c1197 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b383 : ¬ v 383 := u2x0 h.g23.c2072 b371
  have b391 : ¬ v 391 := u2x0 h.g23.c2094 b371
  have b34 : ¬ v 34 := u4x0 (d4377 v h) (neg2 b443) (neg2 b476) (neg2 b174)
  have b26 : v 26 := u9x0 (d4381 v h) b34 b156 b151 b136 (neg2 b377) (neg2 b476) (neg2 b59) (neg2 b174)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b415 : ¬ v 415 := u2x0 h.g25.c2198 b376
  have b423 : ¬ v 423 := u2x0 h.g25.c2220 b376
  have b384 : ¬ v 384 := u2x0 h.g23.c2075 (neg2 b60)
  have b281 : ¬ v 281 := u9x0 (d4383 v h) b18 b34 b508 b612 b604 (neg2 b443) b507 (neg2 b174)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b329 : ¬ v 329 := u9x0 (d4384 v h) b18 b34 b508 b612 b604 (neg2 b443) b507 (neg2 b174)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b3 : v 3 := u5x0 h.g25.c2208 b415 b416 b417 b418
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b63 : ¬ v 63 := u3x1 h.g24.c2178 (neg2 b412) b10
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b555 : ¬ v 555 := u3x0 h.g32.c2838 (neg2 b379) b37
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  have b40 : ¬ v 40 := u4x0 (d4385 v h) (neg2 b443) (neg2 b476) (neg2 b174)
  have b509 : ¬ v 509 := u17x0 (d4386 v h) b40 b611 b583 b555 b10 (neg2 b8) b384 (neg2 b26) b391 b383 b251 b246 b33 b392 (neg2 b59) (neg2 b174)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b558 : ¬ v 558 := u3x0 h.g33.c2863 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b275 : ¬ v 275 := u3x1 h.g39.c3445 (neg2 b613) b33
  have b557 : ¬ v 557 := u3x0 h.g33.c2857 (neg2 b317) b40
  have b585 : ¬ v 585 := u3x0 h.g36.c3154 (neg2 b317) b40
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b88 : ¬ v 88 := u5x0 h.g32.c2825 b555 b556 b557 b558
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b2 : v 2 := u5x0 h.g23.c2082 b383 b384 b385 b386
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b249 : v 249 := u6x5 h.g14.c1208 b9 b245 b246 b247 b248
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8) (neg2 b16)

theorem d4390 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 254 ∨ v 583 ∨ v 555 ∨ v 10 ∨ v 585 ∨ v 557 ∨ v 584 ∨ v 556 ∨ v 34 ∨ v 251 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b585 : ¬ v 585 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b557 : ¬ v 557 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b558 : ¬ v 558 := u3x0 h.g33.c2860 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b88 : ¬ v 88 := u5x0 h.g32.c2825 b555 b556 b557 b558
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  exact u6x6 h.g14.c1222 b10 b250 b251 b252 b253 b254

theorem d4391 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 475 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b444 : ¬ v 444 := u4x2 h.g41.c3858 (neg2 b174) (neg2 b209) (neg2 b475)
  have b446 : ¬ v 446 := u4x2 h.g41.c3860 (neg2 b174) (neg2 b209) (neg2 b475)
  have b445 : ¬ v 445 := u4x2 h.g41.c3859 (neg2 b174) (neg2 b209) (neg2 b475)
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b32 : v 32 := u3x2 h.g27.c2424 (neg2 b475) (neg2 b382)
  have b24 : v 24 := u3x2 h.g26.c2298 (neg2 b443) (neg2 b382)
  exact u4x4 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29) (neg2 b32)

theorem d4392 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 583 ∨ v 555 ∨ v 10 ∨ v 585 ∨ v 557 ∨ v 441 ∨ v 439 ∨ v 584 ∨ v 556 ∨ v 34 ∨ v 440 ∨ v 251 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inl z))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b585 : ¬ v 585 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b557 : ¬ v 557 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b439 : ¬ v 439 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b442 : v 442 := u5x4 h.g26.c2274 b16 b439 b440 b441
  have b329 : ¬ v 329 := u12x0 (d4390 v h) b254 b583 b555 b10 b585 b557 b584 b556 b34 b251 b250
  exact u2x2 h.g26.c2271 (neg2 b442) b329

theorem d4394 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 475 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b444 : ¬ v 444 := u4x2 h.g41.c3858 (neg2 b174) (neg2 b209) (neg2 b475)
  have b446 : ¬ v 446 := u4x2 h.g41.c3860 (neg2 b174) (neg2 b209) (neg2 b475)
  have b445 : ¬ v 445 := u4x2 h.g41.c3859 (neg2 b174) (neg2 b209) (neg2 b475)
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b30 : v 30 := u3x2 h.g27.c2422 (neg2 b475) (neg2 b380)
  have b22 : v 22 := u3x2 h.g26.c2296 (neg2 b443) (neg2 b380)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d4405 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 18 ∨ v 34 ∨ v 78 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d4406 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 34 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b85 : v 85 := u6x0 (d4405 v h) b18 b34 b78 (neg2 b59) (neg2 b174)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b444 : ¬ v 444 := u4x2 h.g41.c3858 (neg2 b174) (neg2 b209) (neg2 b475)
  have b446 : ¬ v 446 := u4x2 h.g41.c3860 (neg2 b174) (neg2 b209) (neg2 b475)
  have b445 : ¬ v 445 := u4x2 h.g41.c3859 (neg2 b174) (neg2 b209) (neg2 b475)
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b435 : ¬ v 435 := u2x0 h.g25.c2253 b376
  have b371 : ¬ v 371 := u3x1 h.g26.c2292 (neg2 b443) b17
  have b403 : ¬ v 403 := u2x0 h.g24.c2127 b371
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b381 : ¬ v 381 := u3x1 h.g26.c2297 (neg2 b443) b23
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b84 : v 84 := u2x1 h.g7.c661 (neg2 b112)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b404 : ¬ v 404 := u2x0 h.g24.c2130 (neg2 b65)
  have b436 : ¬ v 436 := u2x0 h.g25.c2256 (neg2 b65)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b179 : v 179 := u6x5 h.g10.c932 b5 b175 b176 b177 b178
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b13 : ¬ v 13 := u4x0 h.g0.c28 (neg2 b15) (neg2 b14) (neg2 b16)
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  exact u5x5 h.g24.c2137 b13 b403 b404 b405 b406

theorem d4407 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 25 ∨ v 34 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b444 : ¬ v 444 := u4x2 h.g41.c3858 (neg2 b174) (neg2 b209) (neg2 b475)
  have b446 : ¬ v 446 := u4x2 h.g41.c3860 (neg2 b174) (neg2 b209) (neg2 b475)
  have b445 : ¬ v 445 := u4x2 h.g41.c3859 (neg2 b174) (neg2 b209) (neg2 b475)
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b371 : ¬ v 371 := u3x1 h.g26.c2292 (neg2 b443) b17
  have b403 : ¬ v 403 := u2x0 h.g24.c2127 b371
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b435 : ¬ v 435 := u2x0 h.g25.c2253 b376
  have b85 : v 85 := u6x0 (d4405 v h) b18 b34 b78 (neg2 b59) (neg2 b174)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b23 : v 23 := u7x0 (d4406 v h) (neg2 b26) (neg2 b25) b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b381 : ¬ v 381 := u3x1 h.g27.c2423 (neg2 b475) b31
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b404 : ¬ v 404 := u2x0 h.g24.c2130 (neg2 b65)
  have b436 : ¬ v 436 := u2x0 h.g25.c2256 (neg2 b65)
  have b84 : v 84 := u2x1 h.g8.c689 (neg2 b122)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b91 : v 91 := u2x1 h.g7.c664 (neg2 b113)
  have b93 : ¬ v 93 := u2x1 h.g7.c665 (neg2 b113)
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b184 : v 184 := u6x5 h.g11.c946 b6 b180 b181 b182 b183
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g0.c57 (neg2 b2) (neg2 b25) (neg2 b26)
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b179 : v 179 := u6x5 h.g10.c932 b5 b175 b176 b177 b178
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b14 : v 14 := u5x0 h.g25.c2263 b435 b436 b437 b438
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b13 : ¬ v 13 := u4x0 h.g0.c28 (neg2 b15) (neg2 b14) (neg2 b16)
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  exact u5x5 h.g24.c2137 b13 b403 b404 b405 b406

theorem d4408 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 26 ∨ v 17 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d4409 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 34 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b26 : ¬ v 26 := u6x0 (d4407 v h) (neg2 b25) b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b38 : ¬ v 38 := u6x0 (d4408 v h) b26 b17 (neg2 b475) (neg2 b59) (neg2 b174)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d4410 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 113 ∨ v 26 ∨ v 34 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b38 : ¬ v 38 := u6x0 (d4408 v h) b26 b17 (neg2 b475) (neg2 b59) (neg2 b174)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  exact u2x2 h.g9.c818 (neg2 b153) b31

theorem d4411 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 33 ∨ v 25 ∨ v 58 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d4412 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 23 ∨ v 26 ∨ v 34 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b85 : v 85 := u7x0 (d4378 v h) b26 b34 b156 b151 (neg2 b59) (neg2 b174)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b17 : v 17 := u7x0 (d4410 v h) b113 b26 b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b25 : ¬ v 25 := u5x0 (d4409 v h) b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b22 : ¬ v 22 := u6x0 (d4411 v h) b33 b25 b58 (neg2 b59) (neg2 b174)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b431 : ¬ v 431 := u2x0 h.g25.c2242 b376
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b371 : ¬ v 371 := u3x1 h.g27.c2418 (neg2 b475) b25
  have b399 : ¬ v 399 := u2x0 h.g24.c2116 b371
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b380 : ¬ v 380 := u3x0 (d4394 v h) (neg2 b475) (neg2 b174)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b432 : ¬ v 432 := u2x0 h.g25.c2245 (neg2 b64)
  have b400 : ¬ v 400 := u2x0 h.g24.c2119 (neg2 b64)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b95 : ¬ v 95 := u2x1 h.g8.c693 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b84 : v 84 := u2x1 h.g7.c675 (neg2 b117)
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  exact u5x5 h.g24.c2126 b11 b399 b400 b401 b402

theorem d4413 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 26 ∨ v 34 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b431 : ¬ v 431 := u2x0 h.g25.c2242 b376
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b25 : ¬ v 25 := u5x0 (d4409 v h) b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b85 : v 85 := u7x0 (d4378 v h) b26 b34 b156 b151 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b371 : ¬ v 371 := u3x1 h.g27.c2418 (neg2 b475) b25
  have b399 : ¬ v 399 := u2x0 h.g24.c2116 b371
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b380 : ¬ v 380 := u3x0 (d4394 v h) (neg2 b475) (neg2 b174)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b432 : ¬ v 432 := u2x0 h.g25.c2245 (neg2 b64)
  have b400 : ¬ v 400 := u2x0 h.g24.c2119 (neg2 b64)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b17 : v 17 := u7x0 (d4410 v h) b113 b26 b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b22 : ¬ v 22 := u6x0 (d4411 v h) b33 b25 b58 (neg2 b59) (neg2 b174)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b38 : v 38 := u7x0 (d4412 v h) b23 b26 b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b94 : ¬ v 94 := u2x1 h.g8.c679 (neg2 b118)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b84 : v 84 := u2x1 h.g8.c689 (neg2 b122)
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  exact u5x5 h.g24.c2126 b11 b399 b400 b401 b402

theorem d4414 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 34 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u5x0 (d4409 v h) b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d4415 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b25 : ¬ v 25 := u5x0 (d4409 v h) b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b23 : ¬ v 23 := u5x0 (d4414 v h) b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b26 : v 26 := u6x1 (d4413 v h) b23 b34 (neg2 b475) (neg2 b59) (neg2 b174)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d4416 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 122 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b34 : v 34 := u4x0 (d4415 v h) (neg2 b475) (neg2 b59) (neg2 b174)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b431 : ¬ v 431 := u2x0 h.g25.c2242 b376
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b380 : ¬ v 380 := u3x0 (d4394 v h) (neg2 b475) (neg2 b174)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b432 : ¬ v 432 := u2x0 h.g25.c2245 (neg2 b64)
  have b400 : ¬ v 400 := u2x0 h.g24.c2119 (neg2 b64)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b85 : v 85 := u2x1 h.g9.c799 (neg2 b147)
  have b86 : ¬ v 86 := u2x1 h.g9.c800 (neg2 b147)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b371 : ¬ v 371 := u3x1 h.g27.c2418 (neg2 b475) b25
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b399 : ¬ v 399 := u2x0 h.g24.c2116 b371
  have b84 : v 84 := u2x1 h.g7.c661 (neg2 b112)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b94 : ¬ v 94 := u2x1 h.g8.c679 (neg2 b118)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b178 : ¬ v 178 := u2x0 h.g10.c927 (neg2 b91)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b179 : v 179 := u6x5 h.g10.c932 b5 b175 b176 b177 b178
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  exact u5x5 h.g24.c2126 b11 b399 b400 b401 b402

theorem d4417 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b34 : v 34 := u4x0 (d4415 v h) (neg2 b475) (neg2 b59) (neg2 b174)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b431 : ¬ v 431 := u2x0 h.g25.c2242 b376
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b380 : ¬ v 380 := u3x0 (d4394 v h) (neg2 b475) (neg2 b174)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b432 : ¬ v 432 := u2x0 h.g25.c2245 (neg2 b64)
  have b400 : ¬ v 400 := u2x0 h.g24.c2119 (neg2 b64)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b216 : ¬ v 216 := u2x0 h.g12.c1073 b80
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b176 : ¬ v 176 := u2x0 h.g10.c921 b79
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b215 : ¬ v 215 := u2x0 h.g12.c1072 (neg2 b72)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b175 : ¬ v 175 := u2x0 h.g10.c920 (neg2 b57)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b330 : ¬ v 330 := u2x0 h.g19.c1707 (neg2 b59)
  have b325 : ¬ v 325 := u2x0 h.g19.c1677 (neg2 b59)
  have b324 : ¬ v 324 := u2x0 h.g18.c1662 (neg2 b59)
  have b282 : ¬ v 282 := u2x0 h.g15.c1335 (neg2 b59)
  have b277 : ¬ v 277 := u2x0 h.g15.c1305 (neg2 b59)
  have b276 : ¬ v 276 := u2x0 h.g14.c1290 (neg2 b59)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b31 : ¬ v 31 := u5x0 (d4416 v h) b122 (neg2 b475) (neg2 b59) (neg2 b174)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b93 : ¬ v 93 := u2x1 h.g9.c803 (neg2 b148)
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b371 : ¬ v 371 := u3x1 h.g27.c2418 (neg2 b475) b25
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b399 : ¬ v 399 := u2x0 h.g24.c2116 b371
  have b84 : v 84 := u2x1 h.g7.c675 (neg2 b117)
  have b91 : v 91 := u2x1 h.g7.c664 (neg2 b113)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b219 : v 219 := u6x5 h.g12.c1084 b8 b215 b216 b217 b218
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b329 : ¬ v 329 := u6x0 h.g19.c1705 b330 b331 b332 b333 b334
  have b281 : ¬ v 281 := u6x0 h.g15.c1333 b282 b283 b284 b285 b286
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b278 : ¬ v 278 := u3x0 h.g15.c1313 (neg2 b84) b1
  have b326 : ¬ v 326 := u3x0 h.g19.c1685 (neg2 b84) b1
  have b327 : ¬ v 327 := u3x0 h.g19.c1692 (neg2 b91) b1
  have b279 : ¬ v 279 := u3x0 h.g15.c1320 (neg2 b91) b1
  have b179 : v 179 := u6x5 h.g10.c932 b5 b175 b176 b177 b178
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  have b275 : ¬ v 275 := u6x0 h.g14.c1288 b276 b277 b278 b279 b280
  have b323 : ¬ v 323 := u6x0 h.g18.c1660 b324 b325 b326 b327 b328
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  exact u5x5 h.g24.c2126 b11 b399 b400 b401 b402

theorem d4418 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b78 : ¬ v 78 := u2x1 h.g27.c2412 (neg2 b475)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b34 : v 34 := u4x0 (d4415 v h) (neg2 b475) (neg2 b59) (neg2 b174)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b122 : v 122 := u4x0 (d4417 v h) (neg2 b475) (neg2 b59) (neg2 b174)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d4419 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 414 ∨ v 18 ∨ v 26 ∨ v 610 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b603 : ¬ v 603 := u2x0 h.g37.c3340 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b605 : ¬ v 605 := u3x0 h.g38.c3364 (neg2 b281) b18
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b25 : v 25 := u3x2 h.g38.c3396 (neg2 b608) (neg2 b59)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  exact u3x3 h.g38.c3373 (neg2 b606) (neg2 b335) b19

theorem d4420 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 151 ∨ v 146 ∨ v 18 ∨ v 26 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inl z))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d4421 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 123 ∨ v 122 ∨ v 614 ∨ ¬ v 510 ∨ ¬ v 59 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b121 : v 121 := u6x2 h.g8.c698 b33 b120 b122 b123 b124
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b58 : v 58 := u2x1 h.g8.c687 (neg2 b121)
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b611 : ¬ v 611 := u2x0 h.g38.c3421 (neg2 b58)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u3x3 h.g39.c3445 (neg2 b613) (neg2 b275) b33

theorem d4422 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u7x0 (d4419 v h) b414 b18 b26 b610 (neg2 b59) (neg2 b174)
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b38 : ¬ v 38 := u7x0 (d4420 v h) b151 b146 b18 b26 (neg2 b59) (neg2 b174)
  have b353 : ¬ v 353 := u3x1 h.g29.c2573 (neg2 b510) b38
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b85 : v 85 := u2x1 h.g9.c799 (neg2 b147)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b33 : v 33 := u7x0 (d4421 v h) b123 b122 b614 (neg2 b510) (neg2 b59) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b343 : v 343 := u6x2 h.g20.c1795 (neg2 b341) b342 b344 b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b607 : ¬ v 607 := u2x0 h.g38.c3386 (neg2 b83)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b281 : ¬ v 281 := u3x1 h.g38.c3405 (neg2 b609) b26
  have b305 : ¬ v 305 := u3x1 h.g38.c3409 (neg2 b609) b30
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b544 : v 544 := u5x2 h.g31.c2702 (neg2 b85) b543 b545 b546
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d4423 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b78 : ¬ v 78 := u7x0 (d4419 v h) b414 b18 b26 b610 (neg2 b59) (neg2 b174)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b38 : ¬ v 38 := u7x0 (d4420 v h) b151 b146 b18 b26 (neg2 b59) (neg2 b174)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b31 : ¬ v 31 := u5x0 (d4422 v h) (neg2 b34) (neg2 b478) (neg2 b59) (neg2 b174)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b359 : ¬ v 359 := u3x1 h.g28.c2448 (neg2 b478) b31
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b33 : v 33 := u7x0 (d4421 v h) b123 b122 b614 (neg2 b510) (neg2 b59) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b343 : v 343 := u6x2 h.g20.c1795 (neg2 b341) b342 b344 b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b571 : ¬ v 571 := u2x0 h.g34.c3007 (neg2 b83)
  have b607 : ¬ v 607 := u2x0 h.g38.c3386 (neg2 b83)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b281 : ¬ v 281 := u3x1 h.g38.c3405 (neg2 b609) b26
  have b311 : ¬ v 311 := u3x1 h.g38.c3410 (neg2 b609) b31
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b573 : ¬ v 573 := u2x0 h.g34.c3024 b311
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b572 : v 572 := u5x2 h.g34.c2999 (neg2 b92) b571 b573 b574
  have b60 : v 60 := u2x1 h.g24.c2173 (neg2 b412)
  exact u3x3 h.g34.c3018 (neg2 b572) (neg2 b60) b4

theorem d4425 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 26 ∨ v 608 ∨ v 414 ∨ v 610 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u3x3 h.g38.c3405 (neg2 b609) (neg2 b281) b26

theorem d4426 (v : Nat → Prop) (h : Inputs v) : v 151 ∨ v 152 ∨ v 112 ∨ v 26 ∨ ¬ v 33 ∨ v 25 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b151 : ¬ v 151 := fun z => rejected (Or.inl z)
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b329 : ¬ v 329 := u3x1 h.g29.c2570 (neg2 b510) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b78 : ¬ v 78 := u6x0 (d4425 v h) b26 b608 b414 b610 (neg2 b101)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b85 : v 85 := u7x0 (d4378 v h) b26 b34 b156 b151 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b343 : v 343 := u6x2 h.g20.c1795 (neg2 b341) b342 b344 b345 b346
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b111 : v 111 := u6x2 h.g7.c670 b17 b110 b112 b113 b114
  have b372 : ¬ v 372 := u2x0 h.g23.c2039 (neg2 b83)
  have b607 : ¬ v 607 := u2x0 h.g38.c3386 (neg2 b83)
  have b58 : v 58 := u2x1 h.g7.c659 (neg2 b111)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b275 : ¬ v 275 := u3x1 h.g38.c3404 (neg2 b609) b25
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d4427 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 33 ∨ v 158 ∨ v 25 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b329 : ¬ v 329 := u3x1 h.g29.c2570 (neg2 b510) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b78 : ¬ v 78 := u6x0 (d4425 v h) b26 b608 b414 b610 (neg2 b101)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b151 : v 151 := u9x0 (d4426 v h) b152 b112 b26 (neg2 b33) b25 (neg2 b478) (neg2 b59) (neg2 b174)
  exact u2x2 h.g9.c811 (neg2 b151) b78

theorem d4428 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 546 ∨ v 30 ∨ ¬ v 85 ∨ v 608 ∨ v 610 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b305 : v 305 := u2x1 h.g31.c2727 (neg2 b545)
  exact u3x3 h.g38.c3409 (neg2 b609) (neg2 b305) b30

theorem d4429 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 18 ∨ ¬ v 33 ∨ v 25 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b353 : ¬ v 353 := u3x1 h.g28.c2447 (neg2 b478) b30
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b78 : ¬ v 78 := u7x0 (d4428 v h) b546 b30 (neg2 b85) b608 b610 (neg2 b101)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b343 : v 343 := u6x2 h.g20.c1795 (neg2 b341) b342 b344 b345 b346
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b116 : v 116 := u6x2 h.g8.c684 b25 b115 b117 b118 b119
  have b372 : ¬ v 372 := u2x0 h.g23.c2039 (neg2 b83)
  have b607 : ¬ v 607 := u2x0 h.g38.c3386 (neg2 b83)
  have b58 : v 58 := u2x1 h.g7.c673 (neg2 b116)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b275 : ¬ v 275 := u3x1 h.g38.c3404 (neg2 b609) b25
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d4430 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 122 ∨ v 25 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b329 : ¬ v 329 := u3x1 h.g29.c2570 (neg2 b510) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b33 : v 33 := u7x0 (d4421 v h) b123 b122 b614 (neg2 b510) (neg2 b59) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b26 : v 26 := u7x0 (d4427 v h) (neg2 b33) b158 b25 (neg2 b478) (neg2 b59) (neg2 b174)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b157 : ¬ v 157 := u7x0 (d4429 v h) b18 (neg2 b33) b25 (neg2 b478) (neg2 b59) (neg2 b174)
  have b156 : v 156 := u6x2 h.g9.c836 b34 b155 b157 b158 b159
  have b78 : v 78 := u2x1 h.g9.c825 (neg2 b156)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b603 : ¬ v 603 := u2x0 h.g37.c3340 (neg2 b78)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b605 : ¬ v 605 := u3x0 h.g38.c3364 (neg2 b281) b18
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : ¬ v 335 := u3x1 h.g38.c3373 (neg2 b606) b19
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d4431 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 608 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b329 : ¬ v 329 := u3x1 h.g29.c2570 (neg2 b510) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b603 : ¬ v 603 := u2x0 h.g37.c3340 (neg2 b78)
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b26 : v 26 := u6x1 (d4425 v h) (neg2 b78) b608 b414 b610 (neg2 b101)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b613 : ¬ v 613 := u3x0 h.g39.c3446 (neg2 b281) b34
  have b605 : ¬ v 605 := u3x0 h.g38.c3364 (neg2 b281) b18
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  exact u3x3 h.g38.c3373 (neg2 b606) (neg2 b335) b19

theorem d4432 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 375 ∨ v 608 ∨ v 25 ∨ v 610 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u3x3 h.g38.c3404 (neg2 b609) (neg2 b275) b25

theorem d4433 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 25 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b58 : ¬ v 58 := u6x0 (d4432 v h) b375 b608 b25 b610 (neg2 b101)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b78 : ¬ v 78 := u5x0 (d4431 v h) b608 (neg2 b478) (neg2 b59) (neg2 b174)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b39 : v 39 := u6x0 (d4430 v h) b122 b25 (neg2 b478) (neg2 b59) (neg2 b174)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b359 : ¬ v 359 := u3x1 h.g28.c2448 (neg2 b478) b31
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b84 : v 84 := u2x1 h.g7.c675 (neg2 b117)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b85 : v 85 := u7x0 (d4378 v h) b26 b34 b156 b151 (neg2 b59) (neg2 b174)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b344 : ¬ v 344 := u3x0 h.g20.c1821 (neg2 b85) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b343 : v 343 := u6x2 h.g20.c1795 (neg2 b341) b342 b344 b345 b346
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b567 : ¬ v 567 := u2x0 h.g34.c2966 (neg2 b83)
  have b607 : ¬ v 607 := u2x0 h.g38.c3386 (neg2 b83)
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b311 : v 311 := u2x1 h.g34.c2983 (neg2 b569)
  exact u3x3 h.g38.c3410 (neg2 b609) (neg2 b311) b31

theorem d4434 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b342 : ¬ v 342 := u2x0 h.g20.c1797 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b323 : ¬ v 323 := u3x1 h.g28.c2443 (neg2 b478) b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b78 : ¬ v 78 := u5x0 (d4431 v h) b608 (neg2 b478) (neg2 b59) (neg2 b174)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b58 : ¬ v 58 := u6x0 (d4432 v h) b375 b608 b25 b610 (neg2 b101)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b122 : v 122 := u5x0 (d4433 v h) b25 (neg2 b478) (neg2 b59) (neg2 b174)
  have b84 : v 84 := u2x1 h.g8.c689 (neg2 b122)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b353 : ¬ v 353 := u3x1 h.g28.c2447 (neg2 b478) b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b343 : v 343 := u6x2 h.g20.c1795 (neg2 b341) b342 b344 b345 b346
  have b83 : v 83 := u2x1 h.g20.c1811 (neg2 b343)
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b607 : ¬ v 607 := u2x0 h.g38.c3386 (neg2 b83)
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b305 : v 305 := u2x1 h.g31.c2686 (neg2 b541)
  exact u3x3 h.g38.c3409 (neg2 b609) (neg2 b305) b30

theorem d4435 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 350 ∨ v 10 ∨ v 26 ∨ ¬ v 609 ∨ v 151 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b609 : v 609 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b84 : v 84 := u2x1 h.g8.c689 (neg2 b122)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b353 : ¬ v 353 := u3x1 h.g28.c2447 (neg2 b478) b30
  have b305 : ¬ v 305 := u3x1 h.g38.c3409 (neg2 b609) b30
  have b153 : v 153 := u6x4 h.g9.c822 b26 b150 b151 b152 b154
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b111 : v 111 := u6x2 h.g7.c670 b17 b110 b112 b113 b114
  have b539 : ¬ v 539 := u2x0 h.g30.c2669 (neg2 b83)
  have b58 : v 58 := u2x1 h.g7.c659 (neg2 b111)
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  exact u2x2 h.g31.c2678 (neg2 b540) (neg2 b58)

theorem d4436 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 609 ∨ v 78 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b609 : v 609 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b85 : v 85 := u7x0 (d4378 v h) b26 b34 b156 b151 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b122 : ¬ v 122 := u9x0 (d4435 v h) b350 b10 b26 (neg2 b609) b151 (neg2 b478) (neg2 b59) (neg2 b174)
  have b123 : v 123 := u7x1 (d4421 v h) b33 b122 b614 (neg2 b510) (neg2 b59) (neg2 b102)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b359 : ¬ v 359 := u3x1 h.g28.c2448 (neg2 b478) b31
  have b311 : ¬ v 311 := u3x1 h.g38.c3410 (neg2 b609) b31
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b111 : v 111 := u6x2 h.g7.c670 b17 b110 b112 b113 b114
  have b58 : v 58 := u2x1 h.g7.c659 (neg2 b111)
  have b567 : ¬ v 567 := u2x0 h.g33.c2960 (neg2 b58)
  have b568 : ¬ v 568 := u2x0 h.g34.c2975 (neg2 b58)
  exact u5x5 h.g33.c2958 (neg2 b91) b567 b568 b569 b570

theorem d4437 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 609 ∨ v 78 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b609 : v 609 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b26 : v 26 := u6x0 (d4436 v h) (neg2 b609) b78 (neg2 b478) (neg2 b59) (neg2 b174)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b85 : v 85 := u6x0 (d4405 v h) b18 b34 b78 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b359 : ¬ v 359 := u3x1 h.g28.c2448 (neg2 b478) b31
  have b311 : ¬ v 311 := u3x1 h.g38.c3410 (neg2 b609) b31
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b573 : ¬ v 573 := u2x0 h.g34.c3024 b311
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b305 : ¬ v 305 := u3x1 h.g38.c3409 (neg2 b609) b30
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b567 : ¬ v 567 := u2x0 h.g34.c2966 (neg2 b83)
  have b571 : ¬ v 571 := u2x0 h.g34.c3007 (neg2 b83)
  have b544 : v 544 := u5x2 h.g31.c2702 (neg2 b85) b543 b545 b546
  have b568 : v 568 := u5x2 h.g33.c2958 (neg2 b91) b567 b569 b570
  have b572 : v 572 := u5x2 h.g34.c2999 (neg2 b92) b571 b573 b574
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b1 : v 1 := u3x2 h.g34.c2976 (neg2 b568) (neg2 b59)
  have b11 : v 11 := u3x2 h.g34.c2981 (neg2 b568) (neg2 b64)
  have b12 : v 12 := u3x2 h.g34.c3022 (neg2 b572) (neg2 b64)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d4438 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ v 78 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b609 : v 609 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b329 : ¬ v 329 := u3x1 h.g29.c2570 (neg2 b510) b34
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b416 : ¬ v 416 := u2x0 h.g25.c2201 (neg2 b59)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b26 : v 26 := u6x0 (d4436 v h) (neg2 b609) b78 (neg2 b478) (neg2 b59) (neg2 b174)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b85 : v 85 := u6x0 (d4405 v h) b18 b34 b78 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b123 : ¬ v 123 := u6x0 (d4437 v h) (neg2 b609) b78 (neg2 b478) (neg2 b59) (neg2 b174)
  have b122 : v 122 := u7x2 (d4421 v h) b33 b123 b614 (neg2 b510) (neg2 b59) (neg2 b102)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b305 : ¬ v 305 := u3x1 h.g38.c3409 (neg2 b609) b30
  have b148 : v 148 := u6x4 h.g9.c808 b18 b145 b146 b147 b149
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b371 : v 371 := u2x0 h.g22.c2030 (neg2 b83)
  have b377 : v 377 := u2x0 h.g26.c2282 (neg2 b83)
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  have b611 : ¬ v 611 := u2x0 h.g39.c3427 (neg2 b83)
  have b415 : ¬ v 415 := u2x0 h.g25.c2199 (neg2 b371)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b544 : v 544 := u5x2 h.g31.c2702 (neg2 b85) b543 b545 b546
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b60 : ¬ v 60 := u3x1 h.g31.c2721 (neg2 b544) b4
  have b281 : ¬ v 281 := u3x1 h.g39.c3446 (neg2 b613) b34
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  exact u8x8 (d4382 v h) b281 b329 b420 b415 b419 (neg2 b25) b416 (neg2 b27)

theorem d4439 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 608 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b78 : ¬ v 78 := u5x0 (d4431 v h) b608 (neg2 b478) (neg2 b59) (neg2 b174)
  have b609 : ¬ v 609 := u5x0 (d4438 v h) b78 (neg2 b478) (neg2 b59) (neg2 b174)
  have b607 : v 607 := u5x1 h.g38.c3378 (neg2 b101) b608 b609 b610
  have b83 : ¬ v 83 := u2x1 h.g38.c3386 (neg2 b607)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b85 : v 85 := u6x0 (d4405 v h) b18 b34 b78 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b351 : v 351 := u6x4 h.g21.c1840 (neg2 b347) b348 b349 b350 b352
  have b92 : ¬ v 92 := u3x1 h.g21.c1873 (neg2 b351) b10
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d4440 (v : Nat → Prop) (h : Inputs v) : v 608 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b608 : ¬ v 608 := fun z => rejected (Or.inl z)
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b78 : ¬ v 78 := u5x0 (d4431 v h) b608 (neg2 b478) (neg2 b59) (neg2 b174)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b609 : ¬ v 609 := u5x0 (d4438 v h) b78 (neg2 b478) (neg2 b59) (neg2 b174)
  have b607 : v 607 := u5x1 h.g38.c3378 (neg2 b101) b608 b609 b610
  have b83 : ¬ v 83 := u2x1 h.g38.c3386 (neg2 b607)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b18 : v 18 := u5x0 (d4439 v h) b608 (neg2 b478) (neg2 b59) (neg2 b174)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b85 : v 85 := u7x0 (d4378 v h) b26 b34 b156 b151 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b351 : v 351 := u6x4 h.g21.c1840 (neg2 b347) b348 b349 b350 b352
  have b92 : ¬ v 92 := u3x1 h.g21.c1873 (neg2 b351) b10
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d4441 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : v 608 := u4x0 (d4440 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b62 : ¬ v 62 := u3x1 h.g38.c3399 (neg2 b608) b28
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b329 : ¬ v 329 := u3x1 h.g29.c2570 (neg2 b510) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g38.c3397 (neg2 b608) b26
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b611 : ¬ v 611 := u3x0 h.g39.c3429 (neg2 b376) b34
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b281 : ¬ v 281 := u3x1 h.g39.c3446 (neg2 b613) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b411 : v 411 := u4x0 h.g24.c2157 b412 b413 b414
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b85 : v 85 := u7x0 (d4378 v h) b26 b34 b156 b151 (neg2 b59) (neg2 b174)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b338 : ¬ v 338 := u3x0 h.g20.c1776 (neg2 b85) b6
  have b290 : ¬ v 290 := u3x0 h.g16.c1404 (neg2 b85) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b92 : ¬ v 92 := u11x9 (d4046 v h) b6 b444 b443 b337 b289 b290 b338 b340 b292 (neg2 b66)
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b305 : v 305 := u2x1 h.g31.c2727 (neg2 b545)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b38 : v 38 := u3x2 h.g39.c3450 (neg2 b613) (neg2 b305)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d4442 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 350 ∨ v 10 ∨ ¬ v 608 ∨ v 612 ∨ ¬ v 347 ∨ v 348 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : v 608 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b574 : ¬ v 574 := u3x0 h.g34.c3037 (neg2 b347) b10
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b23 : v 23 := u2x1 h.g9.c804 (neg2 b148)
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b65 : ¬ v 65 := u3x1 h.g38.c3402 (neg2 b608) b31
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b571 : ¬ v 571 := u2x0 h.g34.c3007 (neg2 b83)
  have b611 : ¬ v 611 := u2x0 h.g39.c3427 (neg2 b83)
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b311 : v 311 := u2x1 h.g34.c3024 (neg2 b573)
  exact u3x3 h.g39.c3451 (neg2 b613) (neg2 b311) b39

theorem d4443 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u4x0 (d4441 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b608 : v 608 := u4x0 (d4440 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b71 : ¬ v 71 := u3x0 h.g7.c638 (neg2 b100) b17
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b85 : v 85 := u6x0 (d4405 v h) b18 b34 b78 (neg2 b59) (neg2 b174)
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b148 : ¬ v 148 := u8x0 (d4442 v h) b350 b10 (neg2 b608) b612 (neg2 b347) b348 (neg2 b174)
  have b147 : v 147 := u6x3 h.g9.c808 b18 b145 b146 b148 b149
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b64 : ¬ v 64 := u3x1 h.g38.c3401 (neg2 b608) b30
  have b158 : v 158 := u6x4 h.g9.c836 b34 b155 b156 b157 b159
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b611 : ¬ v 611 := u3x0 h.g39.c3433 (neg2 b380) b38
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b349 : v 349 := u6x2 h.g21.c1840 (neg2 b347) b348 b350 b351 b352
  have b305 : ¬ v 305 := u3x1 h.g39.c3450 (neg2 b613) b38
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b543 : ¬ v 543 := u2x0 h.g31.c2710 (neg2 b83)
  exact u5x5 h.g31.c2702 (neg2 b85) b543 b544 b545 b546

theorem d4444 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b507 : ¬ v 507 := u4x3 h.g42.c3940 (neg2 b209) (neg2 b244) (neg2 b478)
  have b508 : ¬ v 508 := u4x3 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b478)
  have b509 : ¬ v 509 := u4x3 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b478)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b34 : ¬ v 34 := u4x0 (d4423 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b329 : ¬ v 329 := u3x1 h.g29.c2570 (neg2 b510) b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b25 : v 25 := u4x0 (d4434 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b78 : v 78 := u4x0 (d4443 v h) (neg2 b478) (neg2 b59) (neg2 b174)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u3x3 h.g39.c3446 (neg2 b613) (neg2 b281) b34

theorem d4445 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b8 : v 8 := u3x2 h.g24.c2168 (neg2 b411) (neg2 b378)
  have b6 : v 6 := u3x2 h.g24.c2167 (neg2 b411) (neg2 b377)
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d4446 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 66 ∨ ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b412 : v 412 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g24.c2175 (neg2 b412) (neg2 b59)
  have b16 : v 16 := u3x2 h.g24.c2181 (neg2 b412) (neg2 b66)
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d4447 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 613 ∨ ¬ v 477 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b34 : v 34 := u3x2 h.g39.c3446 (neg2 b613) (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d4448 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 613 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b281 : ¬ v 281 := u4x0 (d4447 v h) (neg2 b613) (neg2 b477) (neg2 b174)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b299 : ¬ v 299 := u3x1 h.g39.c3449 (neg2 b613) b37
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b365 : ¬ v 365 := u3x1 h.g29.c2575 (neg2 b510) b40
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b445 : ¬ v 445 := u3x0 h.g26.c2315 (neg2 b317) b24
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b443 : v 443 := u4x0 h.g26.c2283 b444 b445 b446
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b382 : ¬ v 382 := u3x1 h.g26.c2298 (neg2 b443) b24
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b62 : ¬ v 62 := u3x1 h.g38.c3399 (neg2 b608) b28
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u4x0 (d4445 v h) (neg2 b378) (neg2 b377) (neg2 b174)
  have b412 : ¬ v 412 := u5x0 (d4446 v h) (neg2 b66) (neg2 b25) (neg2 b32) (neg2 b59)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b34 : v 34 := u3x2 h.g29.c2570 (neg2 b510) (neg2 b329)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b60 : ¬ v 60 := u3x1 h.g38.c3397 (neg2 b608) b26
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  exact u2x2 h.g24.c2149 b376 b60

theorem d4449 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  have b299 : ¬ v 299 := u3x1 h.g39.c3449 (neg2 b613) b37
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b445 : ¬ v 445 := u3x0 h.g26.c2315 (neg2 b317) b24
  have b365 : ¬ v 365 := u3x1 h.g29.c2575 (neg2 b510) b40
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b25 : ¬ v 25 := u4x0 (d4448 v h) (neg2 b613) (neg2 b59) (neg2 b174)
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b607 : v 607 := u5x1 h.g38.c3378 (neg2 b101) b608 b609 b610
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b382 : v 382 := u2x1 h.g38.c3379 (neg2 b607)
  have b371 : ¬ v 371 := u3x1 h.g38.c3387 (neg2 b607) b25
  have b378 : ¬ v 378 := u3x1 h.g38.c3390 (neg2 b607) b28
  have b443 : ¬ v 443 := u3x0 h.g26.c2298 (neg2 b382) b24
  have b387 : ¬ v 387 := u2x0 h.g23.c2083 b371
  have b391 : ¬ v 391 := u2x0 h.g23.c2094 b371
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b17 : v 17 := u3x2 h.g26.c2301 (neg2 b444) (neg2 b59)
  have b388 : ¬ v 388 := u2x0 h.g23.c2086 (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b5 : v 5 := u5x0 h.g23.c2093 b387 b388 b389 b390
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d4450 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 387 ∨ v 372 ∨ ¬ v 510 ∨ v 24 ∨ v 275 ∨ v 614 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inl z))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b17 : v 17 := u3x2 h.g26.c2301 (neg2 b444) (neg2 b59)
  have b388 : ¬ v 388 := u2x0 h.g23.c2086 (neg2 b61)
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b5 : v 5 := u5x0 h.g23.c2093 b387 b388 b389 b390
  have b9 : v 9 := u3x2 h.g23.c2052 (neg2 b373) (neg2 b63)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d4451 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 391 ∨ v 372 ∨ ¬ v 510 ∨ v 392 ∨ v 374 ∨ v 614 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inl z))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u3x3 h.g23.c2052 (neg2 b373) (neg2 b63) b9

theorem d4452 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 388 ∨ v 391 ∨ v 387 ∨ v 392 ∨ v 389 ∨ v 393 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b388 : ¬ v 388 := fun z => rejected (Or.inr (Or.inl z))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b387 : ¬ v 387 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b5 : v 5 := u5x0 h.g23.c2093 b387 b388 b389 b390
  have b7 : v 7 := u5x0 h.g23.c2104 b391 b392 b393 b394
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d4453 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 61 ∨ v 372 ∨ v 374 ∨ ¬ v 347 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d4454 (v : Nat → Prop) (h : Inputs v) : ¬ v 510 ∨ ¬ v 62 ∨ v 443 ∨ v 40 ∨ v 24 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b510 : v 510 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b365 : ¬ v 365 := u3x1 h.g29.c2575 (neg2 b510) b40
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b607 : v 607 := u5x1 h.g38.c3378 (neg2 b101) b608 b609 b610
  have b371 : ¬ v 371 := u3x1 h.g38.c3387 (neg2 b607) b25
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b387 : ¬ v 387 := u2x0 h.g23.c2083 b371
  have b391 : ¬ v 391 := u2x0 h.g23.c2094 b371
  have b444 : ¬ v 444 := u9x0 (d4450 v h) b387 b372 (neg2 b510) b24 b275 b614 (neg2 b59) (neg2 b174)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b605 : ¬ v 605 := u3x0 h.g38.c3365 (neg2 b287) b19
  have b33 : v 33 := u9x0 (d4451 v h) b391 b372 (neg2 b510) b392 b374 b614 (neg2 b59) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b603 : v 603 := u5x1 h.g37.c3337 (neg2 b100) b604 b605 b606
  have b377 : ¬ v 377 := u3x1 h.g38.c3348 (neg2 b603) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b388 : ¬ v 388 := u2x0 h.g23.c2086 (neg2 b61)
  have b7 : ¬ v 7 := u6x0 (d4453 v h) (neg2 b61) b372 b374 (neg2 b347) (neg2 b174)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  exact u5x5 h.g23.c2093 b5 b387 b388 b389 b390

theorem d4455 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 371 ∨ v 378 ∨ v 443 ∨ ¬ v 32 ∨ v 471 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b471 : ¬ v 471 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b391 : ¬ v 391 := u2x0 h.g23.c2094 b371
  have b387 : ¬ v 387 := u2x0 h.g23.c2083 b371
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b510 : ¬ v 510 := u9x0 (d4454 v h) (neg2 b62) b443 b40 b24 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b317 : ¬ v 317 := u3x1 h.g29.c2567 (neg2 b509) b40
  have b605 : ¬ v 605 := u2x0 h.g38.c3362 b317
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b479 : ¬ v 479 := u2x0 h.g28.c2450 b378
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b480 : ¬ v 480 := u2x0 h.g28.c2453 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b388 : v 388 := u5x2 h.g23.c2093 b5 b387 b389 b390
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b365 : ¬ v 365 := u3x1 h.g23.c2071 (neg2 b375) b15
  have b61 : ¬ v 61 := u2x1 h.g23.c2086 (neg2 b388)
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b472 : ¬ v 472 := u2x0 h.g27.c2392 b61
  have b603 : ¬ v 603 := u3x0 h.g38.c3348 (neg2 b377) b19
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b473 : v 473 := u5x3 h.g27.c2400 b24 b471 b472 b474
  have b604 : v 604 := u5x2 h.g37.c3337 (neg2 b100) b603 b605 b606
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b17 : v 17 := u3x2 h.g38.c3355 (neg2 b604) (neg2 b59)
  have b43 : ¬ v 43 := u4x2 h.g5.c466 (neg2 b27) (neg2 b32) (neg2 b48)
  have b45 : ¬ v 45 := u4x2 h.g5.c473 (neg2 b29) (neg2 b32) (neg2 b48)
  have b44 : ¬ v 44 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41)
  have b587 : ¬ v 587 := u3x0 h.g36.c3174 (neg2 b377) b43
  have b559 : ¬ v 559 := u3x0 h.g33.c2877 (neg2 b377) b43
  have b562 : ¬ v 562 := u3x0 h.g33.c2905 (neg2 b347) b45
  have b590 : ¬ v 590 := u3x0 h.g36.c3202 (neg2 b347) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2887 (neg2 b62) b44
  have b588 : ¬ v 588 := u3x0 h.g36.c3184 (neg2 b62) b44
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  exact u6x6 h.g15.c1378 (neg2 b287) b288 b289 b290 b291 b292

theorem d4456 (v : Nat → Prop) (h : Inputs v) : v 371 ∨ v 378 ∨ v 443 ∨ ¬ v 32 ∨ v 471 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : ¬ v 371 := fun z => rejected (Or.inl z)
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b471 : ¬ v 471 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b510 : ¬ v 510 := u9x0 (d4454 v h) (neg2 b62) b443 b40 b24 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b395 : ¬ v 395 := u2x0 h.g23.c2105 b371
  have b7 : v 7 := u10x0 (d4455 v h) b371 b378 b443 (neg2 b32) b471 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b61 : ¬ v 61 := u6x1 (d4453 v h) (neg2 b7) b372 b374 (neg2 b347) (neg2 b174)
  have b570 : ¬ v 570 := u3x0 h.g34.c2996 (neg2 b347) b9
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b396 : v 396 := u5x2 h.g24.c2115 b9 b395 b397 b398
  have b541 : ¬ v 541 := u3x0 h.g31.c2691 (neg2 b299) b9
  have b569 : ¬ v 569 := u3x0 h.g34.c2988 (neg2 b299) b9
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b63 : ¬ v 63 := u2x1 h.g23.c2108 (neg2 b396)
  have b567 : ¬ v 567 := u3x0 h.g34.c2969 (neg2 b377) b5
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b91 : ¬ v 91 := u5x0 h.g33.c2958 b567 b568 b569 b570
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4457 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 569 ∨ v 541 ∨ v 542 ∨ v 570 ∨ ¬ v 7 ∨ v 375 ∨ v 25 ∨ v 614 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b569 : ¬ v 569 := fun z => rejected (Or.inr (Or.inl z))
  have b541 : ¬ v 541 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b567 : ¬ v 567 := u3x0 h.g34.c2969 (neg2 b377) b5
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b372 : ¬ v 372 := u3x0 h.g23.c2041 (neg2 b377) b5
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b91 : ¬ v 91 := u5x0 h.g33.c2958 b567 b568 b569 b570
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4458 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 371 ∨ ¬ v 299 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b570 : ¬ v 570 := u3x0 h.g34.c2996 (neg2 b347) b9
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b541 : ¬ v 541 := u3x0 h.g31.c2691 (neg2 b299) b9
  have b569 : ¬ v 569 := u3x0 h.g34.c2988 (neg2 b299) b9
  have b377 : ¬ v 377 := u11x0 (d4457 v h) b569 b541 b542 b570 (neg2 b7) b375 b25 b614 (neg2 b59) (neg2 b174)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b372 : v 372 := u6x2 (d4453 v h) (neg2 b7) (neg2 b61) b374 (neg2 b347) (neg2 b174)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b568 : ¬ v 568 := u3x0 h.g34.c2978 (neg2 b61) b5
  have b379 : ¬ v 379 := u3x1 h.g23.c2043 (neg2 b372) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b91 : ¬ v 91 := u5x0 h.g33.c2958 b567 b568 b569 b570
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4459 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 32 ∨ ¬ v 382 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b575 : ¬ v 575 := u3x0 h.g35.c3055 (neg2 b382) b24
  have b547 : ¬ v 547 := u3x0 h.g32.c2758 (neg2 b382) b24
  have b443 : ¬ v 443 := u3x0 h.g26.c2298 (neg2 b382) b24
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b471 : ¬ v 471 := u2x0 h.g27.c2391 (neg2 b382)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b195 : ¬ v 195 := u2x0 h.g11.c976 (neg2 b76)
  have b480 : ¬ v 480 := u2x0 h.g28.c2453 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b479 : ¬ v 479 := u2x0 h.g28.c2450 b378
  have b196 : ¬ v 196 := u2x0 h.g11.c977 b79
  have b510 : ¬ v 510 := u9x0 (d4454 v h) (neg2 b62) b443 b40 b24 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b371 : v 371 := u9x0 (d4456 v h) b378 b443 (neg2 b32) b471 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b341 : ¬ v 341 := u3x1 h.g38.c3415 (neg2 b610) b28
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b7 : ¬ v 7 := u7x0 (d4458 v h) (neg2 b371) (neg2 b299) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b15 : v 15 := u3x2 h.g23.c2046 (neg2 b372) (neg2 b382)
  have b5 : ¬ v 5 := u4x0 h.g0.c74 (neg2 b15) (neg2 b27) (neg2 b32)
  have b9 : ¬ v 9 := u4x0 h.g0.c81 (neg2 b15) (neg2 b29) (neg2 b32)
  have b377 : ¬ v 377 := u3x1 h.g23.c2041 (neg2 b372) b5
  have b570 : ¬ v 570 := u3x0 h.g34.c2996 (neg2 b347) b9
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b379 : ¬ v 379 := u3x1 h.g23.c2043 (neg2 b372) b9
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b43 : ¬ v 43 := u4x3 h.g6.c506 (neg2 b33) (neg2 b35) (neg2 b41)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b549 : ¬ v 549 := u3x0 h.g32.c2771 (neg2 b287) b19
  have b577 : ¬ v 577 := u3x0 h.g35.c3068 (neg2 b287) b19
  have b86 : ¬ v 86 := u5x0 h.g31.c2743 b547 b548 b549 b550
  have b93 : ¬ v 93 := u5x0 h.g34.c3040 b575 b576 b577 b578
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b199 : v 199 := u6x5 h.g11.c988 b43 b195 b196 b197 b198
  have b48 : v 48 := u2x1 h.g11.c987 (neg2 b199)
  have b1 : ¬ v 1 := u4x0 h.g1.c119 (neg2 b15) (neg2 b41) (neg2 b48)
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b91 : ¬ v 91 := u5x0 h.g33.c2958 b567 b568 b569 b570
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4460 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 373 ∨ ¬ v 32 ∨ v 614 ∨ v 613 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  exact u5x5 h.g38.c3419 (neg2 b102) b611 b612 b613 b614

theorem d4461 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 17 ∨ v 58 ∨ v 25 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d4462 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 373 ∨ v 569 ∨ v 567 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b569 : ¬ v 569 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b570 : ¬ v 570 := u3x0 h.g34.c2996 (neg2 b347) b9
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b91 : v 91 := u6x0 (d4461 v h) b17 b58 b25 (neg2 b59) (neg2 b174)
  have b568 : v 568 := u5x2 h.g33.c2958 (neg2 b91) b567 b569 b570
  have b65 : v 65 := u2x1 h.g34.c2974 (neg2 b568)
  have b1 : v 1 := u3x2 h.g34.c2976 (neg2 b568) (neg2 b59)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b13 : v 13 := u3x2 h.g23.c2054 (neg2 b373) (neg2 b65)
  exact u4x4 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33) (neg2 b39)

theorem d4463 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ v 443 ∨ ¬ v 32 ∨ v 471 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b471 : ¬ v 471 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b474 : ¬ v 474 := u2x0 h.g27.c2398 (neg2 b365)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b5 : ¬ v 5 := u6x0 (d4460 v h) (neg2 b373) (neg2 b32) b614 b613 (neg2 b174)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b472 : ¬ v 472 := u2x0 h.g27.c2392 b61
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b473 : v 473 := u5x3 h.g27.c2400 b24 b471 b472 b474
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b43 : ¬ v 43 := u4x2 h.g5.c466 (neg2 b27) (neg2 b32) (neg2 b48)
  have b45 : ¬ v 45 := u4x2 h.g5.c473 (neg2 b29) (neg2 b32) (neg2 b48)
  have b587 : ¬ v 587 := u3x0 h.g36.c3174 (neg2 b377) b43
  have b559 : ¬ v 559 := u3x0 h.g33.c2877 (neg2 b377) b43
  have b562 : ¬ v 562 := u3x0 h.g33.c2905 (neg2 b347) b45
  have b590 : ¬ v 590 := u3x0 h.g36.c3202 (neg2 b347) b45
  have b9 : v 9 := u8x0 (d4462 v h) (neg2 b373) b569 b567 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b66 : ¬ v 66 := u3x1 h.g23.c2055 (neg2 b373) b15
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b290 : ¬ v 290 := u2x0 h.g16.c1402 b89
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  exact u6x6 h.g15.c1378 (neg2 b287) b288 b289 b290 b291 b292

theorem d4464 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 382 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b471 : ¬ v 471 := u2x0 h.g27.c2391 (neg2 b382)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35)
  have b443 : ¬ v 443 := u3x0 h.g26.c2298 (neg2 b382) b24
  have b378 : v 378 := u7x0 (d4459 v h) (neg2 b32) (neg2 b382) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b510 : ¬ v 510 := u3x0 h.g29.c2575 (neg2 b365) b40
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b7 : v 7 := u9x0 (d4463 v h) (neg2 b378) b443 (neg2 b32) b471 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b371 : ¬ v 371 := u7x1 (d4458 v h) (neg2 b7) (neg2 b299) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b570 : ¬ v 570 := u3x0 h.g34.c2996 (neg2 b347) b9
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b541 : ¬ v 541 := u3x0 h.g31.c2691 (neg2 b299) b9
  have b569 : ¬ v 569 := u3x0 h.g34.c2988 (neg2 b299) b9
  have b372 : ¬ v 372 := u2x0 h.g23.c2032 b371
  have b377 : ¬ v 377 := u11x0 (d4457 v h) b569 b541 b542 b570 (neg2 b7) b375 b25 b614 (neg2 b59) (neg2 b174)
  have b61 : ¬ v 61 := u6x1 (d4453 v h) (neg2 b7) b372 b374 (neg2 b347) (neg2 b174)
  exact u2x2 h.g26.c2275 b377 b61

theorem d4465 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 372 ∨ ¬ v 382 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b63 : ¬ v 63 := u3x1 h.g23.c2052 (neg2 b373) b9
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b611 : ¬ v 611 := u3x0 h.g39.c3432 (neg2 b379) b37
  have b567 : ¬ v 567 := u3x0 h.g34.c2971 (neg2 b379) b9
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b569 : v 569 := u8x2 (d4462 v h) b9 (neg2 b373) b567 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b311 : v 311 := u2x1 h.g34.c2983 (neg2 b569)
  have b7 : v 7 := u3x2 h.g34.c2987 (neg2 b569) (neg2 b293)
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b443 : ¬ v 443 := u3x0 h.g26.c2298 (neg2 b382) b24
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  exact u3x3 h.g26.c2314 (neg2 b445) (neg2 b311) b23

theorem d4466 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 606 ∨ ¬ v 91 ∨ ¬ v 612 ∨ v 567 ∨ v 569 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b606 : v 606 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b569 : ¬ v 569 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  have b359 : ¬ v 359 := u3x1 h.g38.c3377 (neg2 b606) b23
  have b568 : ¬ v 568 := u2x0 h.g34.c2974 b65
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  exact u5x5 h.g33.c2958 (neg2 b91) b567 b568 b569 b570

theorem d4467 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 610 ∨ v 567 ∨ v 603 ∨ ¬ v 373 ∨ v 569 ∨ v 605 ∨ v 25 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b610 : v 610 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b569 : ¬ v 569 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b605 : ¬ v 605 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b91 : v 91 := u6x0 (d4461 v h) b17 b58 b25 (neg2 b59) (neg2 b174)
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b31 : ¬ v 31 := u7x0 (d4466 v h) (neg2 b606) (neg2 b91) (neg2 b612) b567 b569 (neg2 b174)
  have b359 : ¬ v 359 := u3x1 h.g38.c3418 (neg2 b610) b31
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b568 : v 568 := u5x2 h.g33.c2958 (neg2 b91) b567 b569 b570
  have b65 : v 65 := u2x1 h.g34.c2974 (neg2 b568)
  have b1 : v 1 := u3x2 h.g34.c2976 (neg2 b568) (neg2 b59)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  have b13 : v 13 := u3x2 h.g23.c2054 (neg2 b373) (neg2 b65)
  exact u4x4 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33) (neg2 b39)

theorem d4468 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b559 : v 559 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b43 : v 43 := u3x2 h.g33.c2877 (neg2 b559) (neg2 b377)
  have b44 : v 44 := u3x2 h.g33.c2878 (neg2 b559) (neg2 b378)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d4469 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b587 : v 587 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b44 : v 44 := u3x2 h.g36.c3175 (neg2 b587) (neg2 b378)
  have b43 : v 43 := u3x2 h.g36.c3174 (neg2 b587) (neg2 b377)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d4470 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 9 ∨ ¬ v 382 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b32 : ¬ v 32 := u6x0 (d4464 v h) (neg2 b382) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b317 : ¬ v 317 := u3x1 h.g28.c2441 (neg2 b477) b32
  have b605 : ¬ v 605 := u2x0 h.g38.c3362 b317
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b503 : ¬ v 503 := u2x0 h.g29.c2517 (neg2 b382)
  have b552 : ¬ v 552 := u3x0 h.g32.c2802 (neg2 b59) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b504 : ¬ v 504 := u2x0 h.g29.c2518 b62
  have b603 : ¬ v 603 := u3x0 h.g38.c3348 (neg2 b377) b19
  have b567 : ¬ v 567 := u3x0 h.g34.c2969 (neg2 b377) b5
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b506 : ¬ v 506 := u2x0 h.g29.c2524 (neg2 b365)
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b554 : ¬ v 554 := u3x0 h.g32.c2824 (neg2 b365) b32
  have b505 : v 505 := u5x3 h.g29.c2526 b32 b503 b504 b506
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b87 : ¬ v 87 := u6x5 (d4164 v h) b28 b554 b552 (neg2 b293) (neg2 b378)
  have b48 : v 48 := u2x1 h.g29.c2522 (neg2 b505)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b612 : ¬ v 612 := u10x0 (d4467 v h) (neg2 b610) b567 b603 (neg2 b373) b569 b605 b25 (neg2 b59) (neg2 b174)
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b80 : ¬ v 80 := u2x1 h.g38.c3424 (neg2 b611)
  have b82 : ¬ v 82 := u2x1 h.g39.c3426 (neg2 b611)
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b45 : ¬ v 45 := u4x2 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b48)
  have b562 : ¬ v 562 := u3x0 h.g33.c2905 (neg2 b347) b45
  have b590 : ¬ v 590 := u3x0 h.g36.c3202 (neg2 b347) b45
  have b560 : ¬ v 560 := u3x0 h.g33.c2888 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b559 : ¬ v 559 := u4x0 (d4468 v h) (neg2 b378) (neg2 b377) (neg2 b174)
  have b89 : ¬ v 89 := u4x0 (d4242 v h) b562 b559 b560
  have b296 : ¬ v 296 := u2x0 h.g16.c1447 b89
  have b297 : v 297 := u6x4 h.g16.c1423 (neg2 b293) b294 b295 b296 b298
  have b587 : ¬ v 587 := u4x0 (d4469 v h) (neg2 b378) (neg2 b377) (neg2 b174)
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  exact u4x4 (d4244 v h) (neg2 b96) b588 b587 b590

theorem d4471 (v : Nat → Prop) (h : Inputs v) : v 372 ∨ ¬ v 382 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b372 : ¬ v 372 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u6x0 (d4464 v h) (neg2 b382) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b551 : ¬ v 551 := u3x0 h.g32.c2799 (neg2 b382) b32
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b471 : ¬ v 471 := u2x0 h.g27.c2391 (neg2 b382)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b552 : ¬ v 552 := u3x0 h.g32.c2802 (neg2 b59) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b553 : ¬ v 553 := u3x0 h.g32.c2813 (neg2 b293) b28
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b480 : ¬ v 480 := u2x0 h.g28.c2453 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b9 : v 9 := u7x0 (d4465 v h) b372 (neg2 b382) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b373 : ¬ v 373 := u7x0 (d4470 v h) (neg2 b9) (neg2 b382) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b607 : v 607 := u5x1 h.g38.c3378 (neg2 b101) b608 b609 b610
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b80 : ¬ v 80 := u2x1 h.g38.c3383 (neg2 b607)
  have b371 : ¬ v 371 := u3x1 h.g38.c3387 (neg2 b607) b25
  have b378 : ¬ v 378 := u3x1 h.g38.c3390 (neg2 b607) b28
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b387 : ¬ v 387 := u2x0 h.g23.c2083 b371
  have b391 : ¬ v 391 := u2x0 h.g23.c2094 b371
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b479 : ¬ v 479 := u2x0 h.g28.c2450 b378
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b568 : ¬ v 568 := u3x0 h.g34.c2979 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b51 : ¬ v 51 := u4x2 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b52)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b388 : v 388 := u5x2 h.g23.c2093 b5 b387 b389 b390
  have b61 : ¬ v 61 := u2x1 h.g23.c2086 (neg2 b388)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b472 : ¬ v 472 := u2x0 h.g27.c2392 b61
  have b567 : ¬ v 567 := u3x0 h.g34.c2969 (neg2 b377) b5
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b473 : v 473 := u5x3 h.g27.c2400 b24 b471 b472 b474
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b1 : ¬ v 1 := u4x0 h.g1.c119 (neg2 b15) (neg2 b41) (neg2 b48)
  have b570 : ¬ v 570 := u3x0 h.g34.c2992 (neg2 b323) b1
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b91 : ¬ v 91 := u5x0 h.g33.c2958 b567 b568 b569 b570
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4472 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 372 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g23.c2033 (neg2 b372)
  have b371 : v 371 := u2x1 h.g23.c2032 (neg2 b372)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b570 : ¬ v 570 := u3x0 h.g34.c2996 (neg2 b347) b9
  have b379 : ¬ v 379 := u3x1 h.g23.c2043 (neg2 b372) b9
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b33 : v 33 := u3x2 h.g39.c3428 (neg2 b611) (neg2 b371)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c86 (neg2 b5) (neg2 b33) (neg2 b35)
  have b91 : v 91 := u6x0 (d4461 v h) b17 b58 b25 (neg2 b59) (neg2 b174)
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  exact u5x5 h.g33.c2958 (neg2 b91) b567 b568 b569 b570

theorem d4474 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 371 ∨ v 614 ∨ v 613 ∨ ¬ v 59 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  exact u5x5 h.g38.c3419 (neg2 b102) b611 b612 b613 b614

theorem d4475 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 606 ∨ ¬ v 610 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b606 : v 606 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : v 610 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b23 : v 23 := u3x2 h.g38.c3377 (neg2 b606) (neg2 b359)
  have b31 : v 31 := u3x2 h.g38.c3418 (neg2 b610) (neg2 b359)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d4476 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b552 : ¬ v 552 := u3x0 h.g32.c2802 (neg2 b59) b25
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b553 : ¬ v 553 := u3x0 h.g32.c2813 (neg2 b293) b28
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b230 : ¬ v 230 := u2x0 h.g13.c1114 (neg2 b76)
  have b480 : ¬ v 480 := u2x0 h.g28.c2453 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b32 : ¬ v 32 := u6x0 (d4464 v h) (neg2 b382) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b317 : ¬ v 317 := u3x1 h.g28.c2441 (neg2 b477) b32
  have b579 : ¬ v 579 := u3x0 h.g35.c3096 (neg2 b382) b32
  have b551 : ¬ v 551 := u3x0 h.g32.c2799 (neg2 b382) b32
  have b605 : ¬ v 605 := u2x0 h.g38.c3362 b317
  have b372 : v 372 := u6x0 (d4471 v h) (neg2 b382) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b371 : v 371 := u2x1 h.g23.c2032 (neg2 b372)
  have b58 : ¬ v 58 := u2x1 h.g23.c2033 (neg2 b372)
  have b80 : ¬ v 80 := u2x1 h.g23.c2036 (neg2 b372)
  have b15 : v 15 := u3x2 h.g23.c2046 (neg2 b372) (neg2 b382)
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b231 : ¬ v 231 := u2x0 h.g13.c1115 b80
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b341 : ¬ v 341 := u3x1 h.g38.c3415 (neg2 b610) b28
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b554 : ¬ v 554 := u3x0 h.g32.c2824 (neg2 b365) b32
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b233 : ¬ v 233 := u2x0 h.g13.c1120 b94
  have b232 : ¬ v 232 := u2x0 h.g13.c1117 b87
  have b41 : v 41 := u2x1 h.g28.c2456 (neg2 b481)
  have b5 : ¬ v 5 := u6x0 (d4472 v h) (neg2 b372) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b377 : ¬ v 377 := u3x1 h.g23.c2041 (neg2 b372) b5
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b568 : ¬ v 568 := u3x0 h.g34.c2978 (neg2 b61) b5
  have b33 : v 33 := u6x0 (d4474 v h) (neg2 b371) b614 b613 (neg2 b59) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b44 : ¬ v 44 := u4x3 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b91 : v 91 := u6x0 (d4461 v h) b17 b58 b25 (neg2 b59) (neg2 b174)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b234 : v 234 := u6x5 h.g13.c1126 b44 b230 b231 b232 b233
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b48 : v 48 := u2x1 h.g13.c1125 (neg2 b234)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b1 : ¬ v 1 := u4x0 h.g1.c119 (neg2 b15) (neg2 b41) (neg2 b48)
  have b359 : ¬ v 359 := u4x0 (d4475 v h) (neg2 b606) (neg2 b610) (neg2 b174)
  have b567 : ¬ v 567 := u3x0 h.g34.c2967 (neg2 b371) b1
  have b570 : ¬ v 570 := u2x0 h.g34.c2991 b359
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  exact u3x3 h.g34.c2986 (neg2 b569) (neg2 b287) b5

theorem d4477 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 570 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b382 : ¬ v 382 := u5x0 (d4476 v h) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b58 : ¬ v 58 := u2x1 h.g37.c3248 b382
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b611 : ¬ v 611 := u2x0 h.g38.c3420 b382
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b91 : v 91 := u6x0 (d4461 v h) b17 b58 b25 (neg2 b59) (neg2 b174)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b82 : ¬ v 82 := u2x1 h.g37.c3253 b382
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b5 : ¬ v 5 := u6x0 (d4472 v h) (neg2 b372) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b9 : v 9 := u3x2 h.g23.c2043 (neg2 b372) (neg2 b379)
  have b377 : ¬ v 377 := u3x1 h.g23.c2041 (neg2 b372) b5
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b568 : ¬ v 568 := u3x0 h.g34.c2978 (neg2 b61) b5
  have b567 : v 567 := u5x1 h.g33.c2958 (neg2 b91) b568 b569 b570
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  have b381 : v 381 := u2x1 h.g33.c2959 (neg2 b567)
  have b84 : ¬ v 84 := u3x1 h.g16.c1448 (neg2 b296) b7
  have b13 : v 13 := u3x2 h.g23.c2045 (neg2 b372) (neg2 b381)
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  exact u2x2 h.g7.c666 (neg2 b113) b23

theorem d4478 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ ¬ v 373 ∨ ¬ v 379 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b567 : v 567 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : v 9 := u3x2 h.g34.c2971 (neg2 b567) (neg2 b379)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b377 : ¬ v 377 := u3x1 h.g34.c2969 (neg2 b567) b5
  have b61 : ¬ v 61 := u3x1 h.g23.c2050 (neg2 b373) b5
  exact u2x2 h.g26.c2275 b377 b61

theorem d4479 (v : Nat → Prop) (h : Inputs v) : ¬ v 569 ∨ ¬ v 15 ∨ ¬ v 365 ∨ ¬ v 477 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b569 : v 569 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b311 : v 311 := u2x1 h.g34.c2983 (neg2 b569)
  have b7 : v 7 := u3x2 h.g34.c2987 (neg2 b569) (neg2 b293)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b40 : ¬ v 40 := u4x3 h.g1.c106 (neg2 b7) (neg2 b15) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b510 : ¬ v 510 := u3x0 h.g29.c2575 (neg2 b365) b40
  have b509 : ¬ v 509 := u3x0 h.g29.c2566 (neg2 b311) b39
  exact u4x4 h.g29.c2535 b507 b508 b509 b510

theorem d4480 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b382 : ¬ v 382 := u5x0 (d4476 v h) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b611 : ¬ v 611 := u2x0 h.g38.c3420 b382
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b603 : ¬ v 603 := u2x0 h.g37.c3338 b382
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b15 : v 15 := u3x2 h.g23.c2055 (neg2 b373) (neg2 b66)
  have b567 : ¬ v 567 := u4x0 (d4478 v h) (neg2 b373) (neg2 b379) (neg2 b174)
  have b569 : ¬ v 569 := u5x0 (d4479 v h) (neg2 b15) (neg2 b365) (neg2 b477) (neg2 b174)
  have b605 : v 605 := u10x6 (d4467 v h) (neg2 b612) (neg2 b610) b567 b603 (neg2 b373) b569 b25 (neg2 b59) (neg2 b174)
  have b9 : v 9 := u8x0 (d4462 v h) (neg2 b373) b569 b567 b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b317 : v 317 := u2x1 h.g38.c3362 (neg2 b605)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  exact u3x3 h.g28.c2441 (neg2 b477) (neg2 b317) b32

theorem d4481 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b382 : ¬ v 382 := u5x0 (d4476 v h) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b603 : ¬ v 603 := u2x0 h.g37.c3338 b382
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b611 : ¬ v 611 := u2x0 h.g38.c3420 b382
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b373 : ¬ v 373 := u5x0 (d4480 v h) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b371 : v 371 := u2x1 h.g23.c2032 (neg2 b372)
  have b570 : v 570 := u6x1 (d4477 v h) (neg2 b372) b25 (neg2 b347) (neg2 b59) (neg2 b174)
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b359 : v 359 := u2x1 h.g34.c2991 (neg2 b570)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b606 : ¬ v 606 := u4x1 (d4475 v h) (neg2 b359) (neg2 b610) (neg2 b174)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u3x3 h.g38.c3365 (neg2 b605) (neg2 b287) b19

theorem d4484 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : v 25 := u4x0 (d4481 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b371 : ¬ v 371 := u6x1 (d4474 v h) b33 b614 b613 (neg2 b59) (neg2 b102)
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d4487 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : v 25 := u4x0 (d4481 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b371 : ¬ v 371 := u6x1 (d4474 v h) b33 b614 b613 (neg2 b59) (neg2 b102)
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d4488 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : v 25 := u4x0 (d4481 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b371 : ¬ v 371 := u6x1 (d4474 v h) b33 b614 b613 (neg2 b59) (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b91 : v 91 := u4x0 (d4484 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b84 : v 84 := u4x0 (d4487 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b380 : ¬ v 380 := u3x1 h.g39.c3433 (neg2 b611) b38
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b305 : ¬ v 305 := u3x1 h.g28.c2439 (neg2 b477) b30
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  exact u5x5 h.g30.c2661 (neg2 b84) b539 b540 b541 b542

theorem d4489 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b25 : v 25 := u4x0 (d4481 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b371 : ¬ v 371 := u6x1 (d4474 v h) b33 b614 b613 (neg2 b59) (neg2 b102)
  have b611 : v 611 := u5x1 h.g38.c3419 (neg2 b102) b612 b613 b614
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b379 : ¬ v 379 := u3x1 h.g39.c3432 (neg2 b611) b37
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b91 : v 91 := u4x0 (d4484 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b84 : v 84 := u4x0 (d4487 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b39 : ¬ v 39 := u4x0 (d4488 v h) (neg2 b347) (neg2 b59) (neg2 b174)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b381 : ¬ v 381 := u3x1 h.g39.c3434 (neg2 b611) b39
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b567 : ¬ v 567 := u2x0 h.g33.c2959 b381
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b570 : ¬ v 570 := u3x0 h.g34.c2996 (neg2 b347) b9
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  exact u5x5 h.g33.c2958 (neg2 b91) b567 b568 b569 b570

theorem d4490 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 41 ∨ ¬ v 373 ∨ v 466 ∨ ¬ v 606 ∨ v 463 ∨ v 539 ∨ v 541 ∨ ¬ v 84 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b606 : v 606 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b463 : ¬ v 463 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b541 : ¬ v 541 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b353 : ¬ v 353 := u3x1 h.g38.c3376 (neg2 b606) b22
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b464 : ¬ v 464 := u2x0 h.g27.c2371 (neg2 b64)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b465 : v 465 := u5x3 h.g27.c2378 b22 b463 b464 b466
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u2x2 h.g27.c2374 (neg2 b465) b46

theorem d4491 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 113 ∨ v 17 ∨ v 39 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b91 : v 91 := u2x1 h.g7.c664 (neg2 b113)
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b530 : ¬ v 530 := u2x0 h.g30.c2627 b347
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b448 : ¬ v 448 := u2x0 h.g26.c2327 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b541 : ¬ v 541 := u3x0 h.g31.c2691 (neg2 b299) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b301 : v 301 := u6x2 h.g17.c1468 (neg2 b299) b300 b302 b303 b304
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b63 : ¬ v 63 := u2x1 h.g17.c1485 (neg2 b301)
  have b371 : v 371 := u2x0 h.g22.c2029 (neg2 b82)
  have b372 : ¬ v 372 := u2x0 h.g23.c2038 (neg2 b82)
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b539 : ¬ v 539 := u2x0 h.g30.c2668 (neg2 b82)
  have b381 : v 381 := u2x0 h.g33.c2956 (neg2 b82)
  have b603 : ¬ v 603 := u2x0 h.g38.c3344 (neg2 b82)
  have b528 : ¬ v 528 := u2x0 h.g30.c2622 b63
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b527 : ¬ v 527 := u2x0 h.g30.c2621 (neg2 b380)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b533 : v 533 := u5x3 h.g30.c2641 b39 b531 b532 b534
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b47 : v 47 := u2x1 h.g30.c2637 (neg2 b533)
  have b605 : ¬ v 605 := u3x0 h.g38.c3365 (neg2 b287) b19
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b335 : ¬ v 335 := u3x1 h.g38.c3373 (neg2 b606) b19
  have b323 : ¬ v 323 := u3x1 h.g38.c3371 (neg2 b606) b17
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b22 : v 22 := u10x0 (d4490 v h) (neg2 b41) (neg2 b373) b466 (neg2 b606) b463 b539 b541 (neg2 b84) (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b46 : ¬ v 46 := u4x2 h.g4.c390 (neg2 b22) (neg2 b23) (neg2 b47)
  have b529 : v 529 := u5x3 h.g30.c2630 b38 b527 b528 b530
  exact u2x2 h.g30.c2626 (neg2 b529) b46

theorem d4492 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ v 17 ∨ v 39 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b448 : ¬ v 448 := u2x0 h.g26.c2327 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b91 : v 91 := u2x1 h.g7.c664 (neg2 b113)
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b9 : v 9 := u7x0 (d4491 v h) (neg2 b113) b17 b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b291 : ¬ v 291 := u3x0 h.g16.c1410 (neg2 b91) b5
  have b290 : ¬ v 290 := u3x0 h.g16.c1403 (neg2 b84) b5
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b295 : v 295 := u6x2 h.g16.c1423 (neg2 b293) b294 b296 b297 b298
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b80 : ¬ v 80 := u3x1 h.g16.c1444 (neg2 b295) b28
  have b371 : v 371 := u2x0 h.g22.c2029 (neg2 b82)
  have b372 : ¬ v 372 := u2x0 h.g23.c2038 (neg2 b82)
  have b443 : ¬ v 443 := u2x0 h.g26.c2290 (neg2 b82)
  have b380 : v 380 := u2x0 h.g30.c2659 (neg2 b82)
  have b539 : ¬ v 539 := u2x0 h.g30.c2668 (neg2 b82)
  have b567 : ¬ v 567 := u2x0 h.g34.c2965 (neg2 b82)
  have b382 : v 382 := u2x0 h.g37.c3253 (neg2 b82)
  have b603 : ¬ v 603 := u2x0 h.g38.c3344 (neg2 b82)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b463 : ¬ v 463 := u2x0 h.g27.c2369 (neg2 b380)
  have b471 : ¬ v 471 := u2x0 h.g27.c2391 (neg2 b382)
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b605 : ¬ v 605 := u3x0 h.g38.c3365 (neg2 b287) b19
  have b289 : v 289 := u6x2 h.g15.c1378 (neg2 b287) b288 b290 b291 b292
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b61 : ¬ v 61 := u2x1 h.g16.c1395 (neg2 b289)
  have b365 : v 365 := u2x1 h.g38.c3370 (neg2 b606)
  have b335 : ¬ v 335 := u3x1 h.g38.c3373 (neg2 b606) b19
  have b323 : ¬ v 323 := u3x1 h.g38.c3371 (neg2 b606) b17
  have b472 : ¬ v 472 := u2x0 h.g27.c2392 b61
  have b474 : ¬ v 474 := u2x0 h.g27.c2398 (neg2 b365)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b473 : v 473 := u5x3 h.g27.c2400 b24 b471 b472 b474
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b65 : ¬ v 65 := u3x1 h.g23.c2054 (neg2 b373) b13
  have b1 : ¬ v 1 := u4x0 h.g1.c119 (neg2 b15) (neg2 b41) (neg2 b48)
  have b22 : v 22 := u10x0 (d4490 v h) (neg2 b41) (neg2 b373) b466 (neg2 b606) b463 b539 b541 (neg2 b84) (neg2 b59)
  have b568 : ¬ v 568 := u2x0 h.g34.c2974 b65
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b570 : v 570 := u5x4 h.g33.c2958 (neg2 b91) b567 b568 b569
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b353 : ¬ v 353 := u3x1 h.g34.c2997 (neg2 b570) b11
  exact u2x2 h.g31.c2694 (neg2 b542) b353

theorem d4493 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 604 ∨ v 444 ∨ v 17 ∨ v 446 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b605 : ¬ v 605 := u3x0 h.g38.c3365 (neg2 b287) b19
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : ¬ v 323 := u3x1 h.g38.c3371 (neg2 b606) b17
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d4494 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 143 ∨ v 541 ∨ ¬ v 33 ∨ v 157 ∨ v 30 ∨ v 158 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b541 : ¬ v 541 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b371 : v 371 := u2x1 h.g23.c2032 (neg2 b372)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u3x0 h.g30.c2670 (neg2 b371) b1
  exact u5x5 h.g30.c2661 (neg2 b84) b539 b540 b541 b542

theorem d4495 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 539 ∨ ¬ v 373 ∨ v 450 ∨ v 541 ∨ ¬ v 33 ∨ v 30 ∨ v 17 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b541 : ¬ v 541 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b58 : ¬ v 58 := u6x0 (d4493 v h) b604 b444 b17 b446 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b91 : v 91 := u6x0 (d4461 v h) b17 b58 b25 (neg2 b59) (neg2 b174)
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b448 : ¬ v 448 := u2x0 h.g26.c2327 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b449 : v 449 := u5x3 h.g26.c2334 b17 b447 b448 b450
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b341 : ¬ v 341 := u3x1 h.g38.c3415 (neg2 b610) b28
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  have b295 : v 295 := u6x2 h.g16.c1423 (neg2 b293) b294 b296 b297 b298
  have b495 : v 495 := u5x1 h.g28.c2504 b30 b496 b497 b498
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b380 : ¬ v 380 := u2x1 h.g28.c2495 (neg2 b495)
  exact u2x2 h.g30.c2659 b380 (neg2 b82)

theorem d4496 (v : Nat → Prop) (h : Inputs v) : v 371 ∨ ¬ v 91 ∨ v 157 ∨ v 158 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : ¬ v 371 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  exact u6x6 h.g16.c1423 (neg2 b293) b294 b295 b296 b297 b298

theorem d4497 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ ¬ v 371 ∨ v 143 ∨ ¬ v 33 ∨ v 157 ∨ v 158 ∨ v 142 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b1 : v 1 := u3x2 h.g30.c2670 (neg2 b539) (neg2 b371)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b34 : v 34 := u6x0 h.g9.c836 b155 b156 b157 b158 b159
  exact u4x4 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33) (neg2 b34)

theorem d4498 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 39 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b113 : ¬ v 113 := u6x0 (d4492 v h) b17 b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b58 : ¬ v 58 := u6x0 (d4493 v h) b604 b444 b17 b446 (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b91 : v 91 := u6x0 (d4461 v h) b17 b58 b25 (neg2 b59) (neg2 b174)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b372 : ¬ v 372 := u10x0 (d4494 v h) b143 b541 (neg2 b33) b157 b30 b158 (neg2 b84) (neg2 b59) (neg2 b174)
  have b371 : v 371 := u7x0 (d4496 v h) (neg2 b91) b157 b158 (neg2 b84) (neg2 b59) (neg2 b174)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b539 : ¬ v 539 := u9x0 (d4497 v h) (neg2 b371) b143 (neg2 b33) b157 b158 b142 (neg2 b59) (neg2 b174)
  have b603 : ¬ v 603 := u3x0 h.g38.c3346 (neg2 b371) b17
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b450 : v 450 := u11x3 (d4495 v h) (neg2 b371) b539 (neg2 b373) b541 (neg2 b33) b30 b17 (neg2 b84) (neg2 b59) (neg2 b174)
  have b605 : ¬ v 605 := u3x0 h.g38.c3365 (neg2 b287) b19
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  exact u3x3 h.g38.c3373 (neg2 b606) (neg2 b335) b19

theorem d4499 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 539 ∨ v 30 ∨ ¬ v 373 ∨ ¬ v 17 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b305 : ¬ v 305 := u3x1 h.g28.c2439 (neg2 b477) b30
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b512 : ¬ v 512 := u2x0 h.g29.c2579 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b341 : ¬ v 341 := u3x1 h.g38.c3415 (neg2 b610) b28
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  have b498 : ¬ v 498 := u2x0 h.g28.c2501 b341
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b496 : ¬ v 496 := u2x0 h.g28.c2497 (neg2 b64)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b497 : ¬ v 497 := u2x0 h.g28.c2500 b46
  have b301 : v 301 := u6x2 h.g17.c1468 (neg2 b299) b300 b302 b303 b304
  have b495 : v 495 := u5x1 h.g28.c2504 b30 b496 b497 b498
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b380 : ¬ v 380 := u2x1 h.g28.c2495 (neg2 b495)
  exact u2x2 h.g30.c2659 b380 (neg2 b82)

theorem d4500 (v : Nat → Prop) (h : Inputs v) : v 371 ∨ v 148 ∨ ¬ v 91 ∨ v 147 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : ¬ v 371 := fun z => rejected (Or.inl z)
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  exact u6x6 h.g16.c1423 (neg2 b293) b294 b295 b296 b297 b298

theorem d4501 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 39 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : v 17 := u5x0 (d4498 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b58 : ¬ v 58 := u2x1 h.g23.c2048 (neg2 b373)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b22 : ¬ v 22 := u6x0 (d4411 v h) b33 b25 b58 (neg2 b59) (neg2 b174)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b371 : v 371 := u7x0 (d4500 v h) b148 (neg2 b91) b147 (neg2 b84) (neg2 b59) (neg2 b174)
  have b539 : v 539 := u8x1 (d4499 v h) (neg2 b371) b30 (neg2 b373) (neg2 b17) (neg2 b84) (neg2 b59) (neg2 b174)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b1 : v 1 := u3x2 h.g30.c2670 (neg2 b539) (neg2 b371)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d4502 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ v 39 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b17 : v 17 := u5x0 (d4498 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b22 : ¬ v 22 := u6x0 (d4411 v h) b33 b25 b58 (neg2 b59) (neg2 b174)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b91 : v 91 := u2x1 h.g7.c678 (neg2 b118)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b371 : v 371 := u7x0 (d4500 v h) b148 (neg2 b91) b147 (neg2 b84) (neg2 b59) (neg2 b174)
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b1 : v 1 := u3x2 h.g30.c2670 (neg2 b539) (neg2 b371)
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d4503 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 143 ∨ v 39 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b539 : ¬ v 539 := u5x0 (d4502 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b373 : ¬ v 373 := u5x0 (d4501 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : v 17 := u5x0 (d4498 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b607 : ¬ v 607 := u3x0 h.g38.c3387 (neg2 b371) b25
  have b614 : v 614 := u6x2 (d4474 v h) b33 (neg2 b371) b613 (neg2 b59) (neg2 b102)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b58 : ¬ v 58 := u2x1 h.g23.c2033 (neg2 b372)
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b22 : ¬ v 22 := u6x0 (d4411 v h) b33 b25 b58 (neg2 b59) (neg2 b174)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b305 : ¬ v 305 := u3x1 h.g28.c2439 (neg2 b477) b30
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  exact u6x6 h.g9.c808 b18 b145 b146 b147 b148 b149

theorem d4504 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 39 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : v 17 := u5x0 (d4498 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b71 : ¬ v 71 := u3x0 h.g7.c640 (neg2 b102) b33
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b371 : ¬ v 371 := u6x0 (d4503 v h) b143 b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b58 : ¬ v 58 := u2x1 h.g22.c2024 b371
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b157 : v 157 := u7x2 (d4496 v h) b371 (neg2 b91) b158 (neg2 b84) (neg2 b59) (neg2 b174)
  have b22 : ¬ v 22 := u6x0 (d4411 v h) b33 b25 b58 (neg2 b59) (neg2 b174)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b85 : v 85 := u2x1 h.g9.c827 (neg2 b157)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b3 : v 3 := u6x0 (d4379 v h) (neg2 b85) b136 b71 (neg2 b59) b139
  have b148 : v 148 := u7x1 (d4500 v h) b371 (neg2 b91) b147 (neg2 b84) (neg2 b59) (neg2 b174)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b92 : v 92 := u2x1 h.g9.c802 (neg2 b148)
  have b296 : ¬ v 296 := u3x0 h.g16.c1449 (neg2 b85) b8
  have b297 : ¬ v 297 := u3x0 h.g16.c1456 (neg2 b92) b8
  exact u6x6 h.g16.c1423 (neg2 b293) b294 b295 b296 b297 b298

theorem d4505 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 118 ∨ v 25 ∨ v 33 ∨ v 123 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d4506 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b17 : v 17 := u5x0 (d4498 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b373 : ¬ v 373 := u5x0 (d4501 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b91 : ¬ v 91 := u5x0 (d4504 v h) b39 (neg2 b84) (neg2 b59) (neg2 b174)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b58 : v 58 := u7x0 (d4505 v h) b118 b25 b33 b123 (neg2 b59) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2024 (neg2 b58)
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b614 : v 614 := u6x2 (d4474 v h) b33 (neg2 b371) b613 (neg2 b59) (neg2 b102)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d4507 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 371 ∨ v 123 ∨ v 118 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  have b614 : v 614 := u6x2 (d4474 v h) b33 (neg2 b371) b613 (neg2 b59) (neg2 b102)
  have b58 : v 58 := u7x0 (d4505 v h) b118 b25 b33 b123 (neg2 b59) (neg2 b174)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d4508 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 91 ∨ v 113 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b58 : ¬ v 58 := u6x0 (d4493 v h) b604 b444 b17 b446 (neg2 b174)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b25 : v 25 := u6x3 (d4461 v h) b91 b17 b58 (neg2 b59) (neg2 b174)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d4509 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 39 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b17 : v 17 := u5x0 (d4508 v h) b91 b113 (neg2 b59) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b371 : ¬ v 371 := u6x1 (d4507 v h) (neg2 b17) b123 b118 (neg2 b59) (neg2 b174)
  have b58 : v 58 := u7x0 (d4505 v h) b118 b25 b33 b123 (neg2 b59) (neg2 b174)
  exact u2x2 h.g22.c2024 b371 (neg2 b58)

theorem d4510 (v : Nat → Prop) (h : Inputs v) : v 371 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : ¬ v 371 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b39 : v 39 := u4x0 (d4506 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b91 : v 91 := u4x0 (d4509 v h) (neg2 b39) (neg2 b59) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b78 : ¬ v 78 := u2x1 h.g22.c2025 b371
  have b82 : ¬ v 82 := u2x1 h.g22.c2029 b371
  have b147 : v 147 := u7x3 (d4500 v h) b371 b148 (neg2 b91) (neg2 b84) (neg2 b59) (neg2 b174)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  exact u6x6 h.g17.c1468 (neg2 b299) b300 b301 b302 b303 b304

theorem d4511 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 30 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b371 : v 371 := u4x0 (d4510 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b39 : v 39 := u4x0 (d4506 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b91 : v 91 := u4x0 (d4509 v h) (neg2 b39) (neg2 b59) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b512 : ¬ v 512 := u2x0 h.g29.c2579 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b301 : v 301 := u6x2 h.g17.c1468 (neg2 b299) b300 b302 b303 b304
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b63 : ¬ v 63 := u2x1 h.g17.c1485 (neg2 b301)
  have b58 : ¬ v 58 := u3x1 h.g17.c1486 (neg2 b301) b9
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b41 : ¬ v 41 := u4x2 h.g5.c449 (neg2 b25) (neg2 b26) (neg2 b42)
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  exact u2x2 h.g29.c2582 (neg2 b513) b41

theorem d4512 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 30 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u5x0 (d4511 v h) b30 (neg2 b84) (neg2 b59) (neg2 b174)
  have b603 : ¬ v 603 := u2x0 h.g37.c3340 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b371 : v 371 := u4x0 (d4510 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b39 : v 39 := u4x0 (d4506 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b91 : v 91 := u4x0 (d4509 v h) (neg2 b39) (neg2 b59) (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b613 : ¬ v 613 := u3x0 (d4449 v h) (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b301 : v 301 := u6x2 h.g17.c1468 (neg2 b299) b300 b302 b303 b304
  have b58 : ¬ v 58 := u3x1 h.g17.c1486 (neg2 b301) b9
  have b10 : v 10 := u3x2 h.g17.c1487 (neg2 b301) (neg2 b78)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b35)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b604 : ¬ v 604 := u3x0 h.g38.c3355 (neg2 b59) b17
  have b614 : v 614 := u6x2 (d4474 v h) b33 (neg2 b371) b613 (neg2 b59) (neg2 b102)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b34 : v 34 := u3x2 h.g39.c3454 (neg2 b614) (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b605 : ¬ v 605 := u3x0 h.g38.c3365 (neg2 b287) b19
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  exact u5x5 h.g37.c3337 (neg2 b100) b603 b604 b605 b606

theorem d4513 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b39 : v 39 := u4x0 (d4506 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b91 : v 91 := u4x0 (d4509 v h) (neg2 b39) (neg2 b59) (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b78 : v 78 := u5x0 (d4511 v h) b30 (neg2 b84) (neg2 b59) (neg2 b174)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b9 : v 9 := u5x0 (d4512 v h) b30 (neg2 b84) (neg2 b59) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b291 : ¬ v 291 := u3x0 h.g16.c1410 (neg2 b91) b5
  have b290 : ¬ v 290 := u3x0 h.g16.c1403 (neg2 b84) b5
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b295 : v 295 := u6x2 h.g16.c1423 (neg2 b293) b294 b296 b297 b298
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b8 : v 8 := u3x2 h.g16.c1442 (neg2 b295) (neg2 b78)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b6 : ¬ v 6 := u4x0 h.g2.c238 (neg2 b8) (neg2 b35) (neg2 b36)
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b287 : ¬ v 287 := u6x0 h.g15.c1378 b288 b289 b290 b291 b292
  have b444 : ¬ v 444 := u3x0 h.g26.c2301 (neg2 b59) b17
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d4514 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b567 : ¬ v 567 := u2x0 h.g33.c2961 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b30 : v 30 := u4x0 (d4513 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b39 : v 39 := u4x0 (d4506 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b91 : v 91 := u4x0 (d4509 v h) (neg2 b39) (neg2 b59) (neg2 b174)
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b31 : ¬ v 31 := u4x1 h.g5.c437 (neg2 b27) (neg2 b35) (neg2 b39)
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b569 : ¬ v 569 := u2x0 h.g34.c2983 b311
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b295 : v 295 := u6x2 h.g16.c1423 (neg2 b293) b294 b296 b297 b298
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b8 : v 8 := u3x2 h.g16.c1442 (neg2 b295) (neg2 b78)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b36) (neg2 b39)
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b1 : ¬ v 1 := u4x0 h.g0.c32 (neg2 b9) (neg2 b17) (neg2 b21)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b359 : ¬ v 359 := u3x1 h.g25.c2196 (neg2 b414) b14
  have b570 : v 570 := u5x4 h.g33.c2958 (neg2 b91) b567 b568 b569
  exact u2x2 h.g34.c2991 (neg2 b570) b359

theorem d4515 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b30 : v 30 := u4x0 (d4513 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b39 : v 39 := u4x0 (d4506 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b91 : v 91 := u4x0 (d4509 v h) (neg2 b39) (neg2 b59) (neg2 b174)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b9 : ¬ v 9 := u5x0 (d4514 v h) (neg2 b78) (neg2 b84) (neg2 b59) (neg2 b174)
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b301 : v 301 := u6x2 h.g17.c1468 (neg2 b299) b300 b302 b303 b304
  have b58 : ¬ v 58 := u3x1 h.g17.c1486 (neg2 b301) b9
  have b10 : v 10 := u3x2 h.g17.c1487 (neg2 b301) (neg2 b78)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b608 : ¬ v 608 := u3x0 h.g38.c3396 (neg2 b59) b25
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b34 : v 34 := u7x2 (d4380 v h) (neg2 b329) b611 b508 b612 b507 (neg2 b174)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  exact u3x3 h.g38.c3413 (neg2 b610) (neg2 b329) b26

theorem d4516 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b145 : ¬ v 145 := u2x0 h.g9.c796 (neg2 b73)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b512 : ¬ v 512 := u2x0 h.g29.c2579 (neg2 b59)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b294 : ¬ v 294 := u2x0 h.g16.c1425 (neg2 b59)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b304 : ¬ v 304 := u3x0 (d4341 v h) (neg2 b244) (neg2 b209)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b39 : v 39 := u4x0 (d4506 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 h.g7.c666 b23
  have b148 : ¬ v 148 := u2x0 h.g9.c804 b23
  have b91 : v 91 := u4x0 (d4509 v h) (neg2 b39) (neg2 b59) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b371 : v 371 := u4x0 (d4510 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b30 : v 30 := u4x0 (d4513 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : ¬ v 78 := u4x0 (d4515 v h) (neg2 b84) (neg2 b59) (neg2 b174)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b146 : ¬ v 146 := u2x0 h.g9.c797 b78
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b18 : v 18 := u6x0 h.g9.c808 b145 b146 b147 b148 b149
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b302 : ¬ v 302 := u3x0 h.g17.c1493 (neg2 b84) b9
  have b295 : v 295 := u6x2 h.g16.c1423 (neg2 b293) b294 b296 b297 b298
  have b301 : v 301 := u6x2 h.g17.c1468 (neg2 b299) b300 b302 b303 b304
  have b82 : v 82 := u2x1 h.g16.c1439 (neg2 b295)
  have b58 : ¬ v 58 := u3x1 h.g16.c1441 (neg2 b295) b7
  have b63 : ¬ v 63 := u2x1 h.g17.c1485 (neg2 b301)
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b513 : v 513 := u5x3 h.g29.c2586 b33 b511 b512 b514
  have b41 : ¬ v 41 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b42)
  exact u2x2 h.g29.c2582 (neg2 b513) b41

theorem d4517 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 58 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b84 : ¬ v 84 := u3x0 (d4516 v h) (neg2 b59) (neg2 b174)
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b123 : v 123 := u6x4 h.g8.c698 b33 b120 b121 b122 b124
  have b118 : v 118 := u6x4 h.g8.c684 b25 b115 b116 b117 b119
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b31 : v 31 := u2x1 h.g8.c680 (neg2 b118)
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d4518 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : ¬ v 84 := u3x0 (d4516 v h) (neg2 b59) (neg2 b174)
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b112 : ¬ v 112 := u2x0 h.g7.c661 b84
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b17 : ¬ v 17 := u4x0 (d4517 v h) b58 (neg2 b59) (neg2 b174)
  have b113 : v 113 := u6x4 h.g7.c670 b17 b110 b111 b112 b114
  have b23 : v 23 := u2x1 h.g7.c666 (neg2 b113)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d4519 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 138 ∨ ¬ v 91 ∨ v 568 ∨ v 567 ∨ v 411 ∨ v 373 ∨ v 372 ∨ ¬ v 299 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b569 : ¬ v 569 := u3x0 h.g34.c2988 (neg2 b299) b9
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b570 : v 570 := u5x4 h.g33.c2958 (neg2 b91) b567 b568 b569
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : ¬ v 413 := u4x3 h.g40.c3573 (neg2 b70) (neg2 b138) (neg2 b375)
  have b412 : ¬ v 412 := u4x3 h.g40.c3572 (neg2 b70) (neg2 b138) (neg2 b375)
  have b359 : v 359 := u2x1 h.g34.c2991 (neg2 b570)
  have b1 : v 1 := u3x2 h.g34.c2992 (neg2 b570) (neg2 b323)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b14 : v 14 := u3x2 h.g25.c2196 (neg2 b414) (neg2 b359)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d4520 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ ¬ v 91 ∨ ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u3x0 (d4518 v h) (neg2 b59) (neg2 b174)
  have b568 : ¬ v 568 := u2x0 h.g34.c2975 (neg2 b58)
  have b567 : ¬ v 567 := u2x0 h.g33.c2960 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b84 : ¬ v 84 := u3x0 (d4516 v h) (neg2 b59) (neg2 b174)
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b475 : ¬ v 475 := u3x0 (d4418 v h) (neg2 b59) (neg2 b174)
  have b478 : ¬ v 478 := u3x0 (d4444 v h) (neg2 b59) (neg2 b174)
  have b477 : v 477 := u5x2 (d4387 v h) b475 b478 (neg2 b59) (neg2 b174)
  have b507 : ¬ v 507 := u4x3 h.g42.c3939 (neg2 b209) (neg2 b244) (neg2 b477)
  have b508 : ¬ v 508 := u4x3 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b477)
  have b347 : ¬ v 347 := u3x0 (d4489 v h) (neg2 b59) (neg2 b174)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b71 : ¬ v 71 := u2x0 h.g40.c3577 (neg2 b138)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b3 : v 3 := u5x3 (d4040 v h) (neg2 b70) b139 b136 b135
  have b9 : v 9 := u11x0 (d4519 v h) (neg2 b3) (neg2 b70) (neg2 b138) (neg2 b91) b568 b567 b411 b373 b372 (neg2 b299)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b570 : v 570 := u5x4 h.g33.c2958 (neg2 b91) b567 b568 b569
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b359 : v 359 := u2x1 h.g34.c2991 (neg2 b570)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b412 : ¬ v 412 := u4x3 h.g40.c3572 (neg2 b70) (neg2 b138) (neg2 b375)
  have b13 : v 13 := u3x2 h.g23.c2070 (neg2 b375) (neg2 b359)
  have b1 : v 1 := u3x2 h.g34.c2992 (neg2 b570) (neg2 b323)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  exact u3x3 h.g25.c2196 (neg2 b414) (neg2 b359) b14

theorem d4521 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 69 ∨ v 68 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : ¬ v 70 := u2x0 h.g40.c3566 (neg2 b136)
  have b71 : ¬ v 71 := u2x0 h.g40.c3575 (neg2 b136)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4522 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b139 : ¬ v 139 := u2x0 h.g9.c774 b99
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b84 : ¬ v 84 := u3x0 (d4516 v h) (neg2 b59) (neg2 b174)
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b137 : ¬ v 137 := u4x0 (d4331 v h) b69 b68 b67
  have b136 : ¬ v 136 := u4x0 (d4521 v h) b69 b68 b67
  have b138 : v 138 := u5x3 h.g8.c736 b135 b136 b137 b139
  have b91 : ¬ v 91 := u4x1 (d4520 v h) b136 (neg2 b59) (neg2 b174)
  have b71 : ¬ v 71 := u2x0 h.g40.c3577 (neg2 b138)
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d4524 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 605 ∨ v 445 ∨ ¬ v 329 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b605 : ¬ v 605 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b446 : ¬ v 446 := u3x0 h.g26.c2318 (neg2 b329) b18
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b604 : v 604 := u5x2 h.g37.c3337 (neg2 b100) b603 b605 b606
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  exact u3x3 h.g38.c3357 (neg2 b604) (neg2 b61) b19

theorem d4526 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 329 ∨ v 613 ∨ ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b275 : v 275 := u8x0 (d4090 v h) b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)
  have b611 : ¬ v 611 := u2x0 h.g38.c3421 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b18 : v 18 := u6x0 (d4524 v h) b605 b445 (neg2 b329) (neg2 b58) (neg2 b174)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b446 : ¬ v 446 := u5x2 (d4049 v h) (neg2 b174) b478 b475 b205
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  exact u3x3 h.g28.c2433 (neg2 b476) (neg2 b66) b32

theorem d4527 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 509 ∨ ¬ v 329 ∨ v 613 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b611 : ¬ v 611 := u2x0 h.g38.c3421 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b510 : ¬ v 510 := u3x0 h.g29.c2570 (neg2 b329) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b612 : v 612 := u5x2 h.g38.c3419 (neg2 b102) b611 b613 b614
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  exact u3x3 h.g39.c3441 (neg2 b612) (neg2 b63) b37

theorem d4528 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 613 ∨ ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b275 : v 275 := u8x0 (d4090 v h) b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b17 : v 17 := u6x0 (d4526 v h) (neg2 b329) b613 (neg2 b9) (neg2 b58) (neg2 b174)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b34 : v 34 := u6x0 (d4527 v h) b509 (neg2 b329) b613 (neg2 b58) (neg2 b174)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  exact u3x3 h.g38.c3399 (neg2 b608) (neg2 b62) b28

theorem d4529 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 608 ∨ v 476 ∨ ¬ v 275 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  exact u3x3 h.g38.c3415 (neg2 b610) (neg2 b341) b28

theorem d4530 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 60 ∨ ¬ v 275 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b18 : ¬ v 18 := u4x0 h.g4.c345 (neg2 b20) (neg2 b34) (neg2 b36)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b604 : ¬ v 604 := u3x0 h.g38.c3356 (neg2 b60) b18
  have b25 : v 25 := u6x0 (d4529 v h) b608 b476 (neg2 b275) (neg2 b58) (neg2 b174)
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b446 : v 446 := u6x4 (d4493 v h) (neg2 b58) b604 b444 b17 (neg2 b174)
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  exact u3x3 h.g38.c3373 (neg2 b606) (neg2 b335) b19

theorem d4531 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 613 ∨ ¬ v 275 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u2x0 h.g38.c3421 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b34 : ¬ v 34 := u5x0 (d4530 v h) (neg2 b60) (neg2 b275) (neg2 b58) (neg2 b174)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b446 : ¬ v 446 := u4x2 h.g42.c3903 (neg2 b174) (neg2 b244) (neg2 b509)
  have b478 : ¬ v 478 := u4x2 h.g42.c3943 (neg2 b209) (neg2 b244) (neg2 b509)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b18 : v 18 := u3x2 h.g26.c2302 (neg2 b444) (neg2 b60)
  exact u4x4 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26) (neg2 b29)

theorem d4533 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 422 ∨ v 60 ∨ v 430 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b43 : ¬ v 43 := u4x2 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b6 : v 6 := u5x0 h.g25.c2219 b419 b420 b421 b422
  have b10 : v 10 := u5x0 h.g25.c2241 b427 b428 b429 b430
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d4534 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ v 60 ∨ ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b416 : ¬ v 416 := u2x0 h.g25.c2200 b60
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b53 : ¬ v 53 := u13x0 (d4085 v h) b391 b387 b392 b388 b5 b7 (neg2 b29) (neg2 b27) (neg2 b36) (neg2 b20) (neg2 b35) (neg2 b21)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b275 : v 275 := u8x0 (d4090 v h) b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b415 : ¬ v 415 := u2x0 h.g25.c2199 (neg2 b371)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b3 : v 3 := u5x0 h.g25.c2208 b415 b416 b417 b418
  have b44 : ¬ v 44 := u6x0 (d4533 v h) b422 b60 b430 (neg2 b58) (neg2 b174)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b8 : v 8 := u5x0 h.g25.c2230 b423 b424 b425 b426
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b448 : v 448 := u5x2 h.g26.c2334 b17 b447 b449 b450
  have b604 : v 604 := u5x2 h.g37.c3337 (neg2 b100) b603 b605 b606
  have b61 : v 61 := u2x1 h.g26.c2326 (neg2 b448)
  exact u3x3 h.g38.c3357 (neg2 b604) (neg2 b61) b19

theorem d4535 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b275 : v 275 := u8x0 (d4090 v h) b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b613 : v 613 := u5x1 (d4528 v h) (neg2 b329) (neg2 b9) (neg2 b58) (neg2 b174)
  have b33 : v 33 := u3x2 h.g39.c3445 (neg2 b613) (neg2 b275)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b18 : v 18 := u6x0 (d4524 v h) b605 b445 (neg2 b329) (neg2 b58) (neg2 b174)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  exact u3x3 h.g38.c3399 (neg2 b608) (neg2 b62) b28

theorem d4536 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b275 : v 275 := u8x0 (d4090 v h) b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)
  have b329 : ¬ v 329 := u4x0 (d4535 v h) (neg2 b9) (neg2 b58) (neg2 b174)
  have b60 : v 60 := u5x1 (d4534 v h) b329 (neg2 b9) (neg2 b58) (neg2 b174)
  have b613 : v 613 := u5x1 (d4531 v h) (neg2 b60) (neg2 b275) (neg2 b58) (neg2 b174)
  have b33 : v 33 := u3x2 h.g39.c3445 (neg2 b613) (neg2 b275)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  exact u6x6 (d4529 v h) b25 b608 b476 (neg2 b275) (neg2 b58) (neg2 b174)

theorem d4537 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b275 : v 275 := u8x0 (d4090 v h) b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)
  have b329 : ¬ v 329 := u4x0 (d4535 v h) (neg2 b9) (neg2 b58) (neg2 b174)
  have b60 : v 60 := u5x1 (d4534 v h) b329 (neg2 b9) (neg2 b58) (neg2 b174)
  have b613 : v 613 := u5x1 (d4531 v h) (neg2 b60) (neg2 b275) (neg2 b58) (neg2 b174)
  have b33 : v 33 := u3x2 h.g39.c3445 (neg2 b613) (neg2 b275)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b605 : ¬ v 605 := u3x0 h.g38.c3363 (neg2 b275) b17
  have b26 : v 26 := u4x0 (d4536 v h) (neg2 b9) (neg2 b58) (neg2 b174)
  have b18 : ¬ v 18 := u4x0 h.g3.c318 (neg2 b21) (neg2 b26) (neg2 b29)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b604 : ¬ v 604 := u3x0 h.g38.c3356 (neg2 b60) b18
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b606 : v 606 := u5x4 h.g37.c3337 (neg2 b100) b603 b604 b605
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  exact u3x3 h.g38.c3373 (neg2 b606) (neg2 b335) b19

theorem d4539 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u3x0 (d4537 v h) (neg2 b58) (neg2 b174)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b5 : v 5 := u9x5 (d4124 v h) b275 b395 b396 b388 b387 b9 (neg2 b27) (neg2 b29)
  have b7 : v 7 := u9x1 (d4096 v h) b275 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d4540 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b275 : v 275 := u3x0 (d4539 v h) (neg2 b58) (neg2 b174)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b9 : ¬ v 9 := u3x0 (d4537 v h) (neg2 b58) (neg2 b174)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b25 : ¬ v 25 := u9x4 (d4138 v h) (neg2 b35) (neg2 b371) (neg2 b379) (neg2 b275) b9 (neg2 b27) (neg2 b323) (neg2 b29)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b480 : v 480 := u5x2 h.g28.c2460 b25 b479 b481 b482
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b608 : v 608 := u5x2 h.g38.c3378 (neg2 b101) b607 b609 b610
  have b62 : v 62 := u2x1 h.g28.c2452 (neg2 b480)
  exact u3x3 h.g38.c3399 (neg2 b608) (neg2 b62) b28

theorem d4541 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b9 : ¬ v 9 := u3x0 (d4537 v h) (neg2 b58) (neg2 b174)
  have b323 : ¬ v 323 := u3x0 (d4540 v h) (neg2 b58) (neg2 b174)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b5 : v 5 := u9x1 (d4099 v h) b323 b395 b396 b388 b387 b9 (neg2 b29) (neg2 b27)
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d4542 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 7 ∨ v 9 ∨ ¬ v 67 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b62 : ¬ v 62 := u2x1 h.g7.c603 (neg2 b67)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b397 : v 397 := u5x3 h.g24.c2115 b9 b395 b396 b398
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d4543 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 9 ∨ ¬ v 67 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b62 : ¬ v 62 := u2x1 h.g7.c603 (neg2 b67)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b275 : v 275 := u9x0 (d4096 v h) b7 b395 b396 b392 b391 b9 (neg2 b20) (neg2 b21)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b323 : v 323 := u5x0 (d4542 v h) b7 b9 (neg2 b67) (neg2 b174)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b25 : ¬ v 25 := u9x4 (d4138 v h) (neg2 b35) (neg2 b371) (neg2 b379) (neg2 b275) b9 (neg2 b27) (neg2 b323) (neg2 b29)
  exact u5x5 h.g28.c2460 b25 b479 b480 b481 b482

theorem d4544 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 67 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b395 : ¬ v 395 := u2x0 h.g23.c2106 (neg2 b379)
  have b61 : ¬ v 61 := u2x1 h.g7.c602 (neg2 b67)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b62 : ¬ v 62 := u2x1 h.g7.c603 (neg2 b67)
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b7 : v 7 := u4x0 (d4543 v h) b9 (neg2 b67) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b323 : v 323 := u7x0 (d4094 v h) b5 (neg2 b67) b387 b9 (neg2 b29) (neg2 b27)
  have b275 : v 275 := u9x0 (d4124 v h) b395 b396 b388 b387 b5 b9 (neg2 b27) (neg2 b29)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b25 : ¬ v 25 := u9x4 (d4138 v h) (neg2 b35) (neg2 b371) (neg2 b379) (neg2 b275) b9 (neg2 b27) (neg2 b323) (neg2 b29)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  exact u5x5 h.g28.c2460 b25 b479 b480 b481 b482

theorem d4545 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 67 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b61 : ¬ v 61 := u2x1 h.g7.c602 (neg2 b67)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b62 : ¬ v 62 := u2x1 h.g7.c603 (neg2 b67)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b9 : v 9 := u3x0 (d4544 v h) (neg2 b67) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b275 : v 275 := u8x0 (d4090 v h) b387 b59 b391 b5 b7 (neg2 b36) (neg2 b35)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b63 : ¬ v 63 := u2x1 h.g7.c604 (neg2 b67)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b17 : v 17 := u5x0 h.g26.c2334 b447 b448 b449 b450
  have b33 : v 33 := u5x0 h.g29.c2586 b511 b512 b513 b514
  exact u4x4 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d4546 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b61 : ¬ v 61 := u2x1 h.g7.c602 (neg2 b67)
  have b62 : ¬ v 62 := u2x1 h.g7.c603 (neg2 b67)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b9 : v 9 := u3x0 (d4544 v h) (neg2 b67) (neg2 b174)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b323 : ¬ v 323 := u3x0 (d4545 v h) (neg2 b67) (neg2 b174)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b389 : v 389 := u5x3 h.g23.c2093 b5 b387 b388 b390
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g6.c518 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d4547 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 62 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d4548 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b17 : ¬ v 17 := u4x0 (d4547 v h) (neg2 b62) b91 (neg2 b174)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d4549 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 61 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b33 : v 33 := u6x0 h.g8.c698 b120 b121 b122 b123 b124
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  exact u4x4 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d4550 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b73 : v 73 := u2x0 h.g10.c868 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b22 : ¬ v 22 := u4x0 (d4549 v h) (neg2 b61) b91 (neg2 b174)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d4551 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 33 ∨ v 375 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b372 : ¬ v 372 := u2x0 h.g23.c2037 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b613 : ¬ v 613 := u3x0 h.g39.c3445 (neg2 b275) b33
  have b514 : v 514 := u5x4 h.g29.c2586 b33 b511 b512 b513
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b347 : v 347 := u2x1 h.g29.c2583 (neg2 b514)
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d4552 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 33 ∨ v 375 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b63 : ¬ v 63 := u2x1 h.g11.c1008 b74
  have b66 : ¬ v 66 := u2x1 h.g11.c1011 b74
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b613 : ¬ v 613 := u3x0 h.g39.c3445 (neg2 b275) b33
  have b514 : v 514 := u5x4 h.g29.c2586 b33 b511 b512 b513
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b347 : v 347 := u2x1 h.g29.c2583 (neg2 b514)
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d4553 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 375 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b75 : v 75 := u4x0 (d4551 v h) b33 b375 (neg2 b174)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b74 : v 74 := u4x0 (d4552 v h) b33 b375 (neg2 b174)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  have b17 : ¬ v 17 := u4x0 h.g3.c312 (neg2 b21) (neg2 b25) (neg2 b29)
  have b110 : v 110 := u6x1 h.g7.c670 b17 b111 b112 b113 b114
  have b73 : ¬ v 73 := u2x1 h.g7.c658 (neg2 b110)
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b63 : ¬ v 63 := u2x1 h.g10.c870 b73
  have b66 : ¬ v 66 := u2x1 h.g10.c873 b73
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b613 : ¬ v 613 := u3x0 h.g39.c3445 (neg2 b275) b33
  have b514 : v 514 := u5x4 h.g29.c2586 b33 b511 b512 b513
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b347 : v 347 := u2x1 h.g29.c2583 (neg2 b514)
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d4554 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 33 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b117 : v 117 := u6x3 h.g8.c684 b25 b115 b116 b118 b119
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u4x4 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d4555 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 608 ∨ v 25 ∨ v 62 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b481 : ¬ v 481 := u2x0 h.g28.c2455 (neg2 b275)
  have b609 : ¬ v 609 := u3x0 h.g38.c3404 (neg2 b275) b25
  have b482 : v 482 := u5x4 h.g28.c2460 b25 b479 b480 b481
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b341 : v 341 := u2x1 h.g28.c2457 (neg2 b482)
  exact u3x3 h.g38.c3415 (neg2 b610) (neg2 b341) b28

theorem d4556 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b61 : ¬ v 61 := u3x0 (d4550 v h) b91 (neg2 b174)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b387 : ¬ v 387 := u2x0 h.g23.c2084 (neg2 b377)
  have b62 : ¬ v 62 := u3x0 (d4548 v h) b91 (neg2 b174)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b388 : ¬ v 388 := u2x0 h.g23.c2085 b59
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b33 : v 33 := u4x0 (d4553 v h) b375 b91 (neg2 b174)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b66 : ¬ v 66 := u4x0 (d4554 v h) (neg2 b33) b91 (neg2 b174)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b275 : ¬ v 275 := u5x0 (d4555 v h) b608 b25 b62 (neg2 b174)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u8x8 (d4452 v h) b323 b388 b391 b387 b392 b389 b393 (neg2 b174)

theorem d4557 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b323 : v 323 := u3x0 (d4556 v h) b91 (neg2 b174)
  have b482 : ¬ v 482 := u2x0 h.g28.c2458 (neg2 b323)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b62 : ¬ v 62 := u3x0 (d4548 v h) b91 (neg2 b174)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b479 : ¬ v 479 := u2x0 h.g28.c2451 (neg2 b371)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b66 : ¬ v 66 := u4x0 (d4554 v h) (neg2 b33) b91 (neg2 b174)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b481 : v 481 := u5x3 h.g28.c2460 b25 b479 b480 b482
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  exact u3x3 h.g38.c3407 (neg2 b609) (neg2 b293) b28

theorem d4558 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b323 : v 323 := u3x0 (d4556 v h) b91 (neg2 b174)
  have b33 : ¬ v 33 := u3x0 (d4557 v h) b91 (neg2 b174)
  have b510 : ¬ v 510 := u3x0 h.g29.c2569 (neg2 b323) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b611 : ¬ v 611 := u3x0 h.g39.c3428 (neg2 b371) b33
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b62 : ¬ v 62 := u3x0 (d4548 v h) b91 (neg2 b174)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b475 : ¬ v 475 := u3x1 (d4391 v h) (neg2 b382) (neg2 b174)
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b299 : ¬ v 299 := u3x1 h.g39.c3449 (neg2 b613) b37
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b478 : ¬ v 478 := u4x2 h.g42.c3942 (neg2 b209) (neg2 b244) (neg2 b508)
  have b477 : ¬ v 477 := u4x2 h.g42.c3941 (neg2 b209) (neg2 b244) (neg2 b508)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d4559 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b35 : v 35 := u3x2 h.g10.c916 (neg2 b174) (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b33 : ¬ v 33 := u3x0 (d4557 v h) b91 (neg2 b174)
  have b66 : v 66 := u3x0 (d4558 v h) b91 (neg2 b174)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b17 : v 17 := u6x0 h.g7.c670 b110 b111 b112 b113 b114
  have b25 : v 25 := u6x0 h.g8.c684 b115 b116 b117 b118 b119
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d4560 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 443 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b446 : ¬ v 446 := u4x2 h.g42.c3902 (neg2 b174) (neg2 b244) (neg2 b508)
  have b445 : ¬ v 445 := u4x2 h.g42.c3901 (neg2 b174) (neg2 b244) (neg2 b508)
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b24 : ¬ v 24 := u6x3 (d4021 v h) (neg2 b209) (neg2 b100) (neg2 b40) b241 b240
  exact u3x3 h.g26.c2307 (neg2 b444) (neg2 b66) b24

theorem d4561 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 23 ∨ v 152 ∨ v 508 ∨ v 33 ∨ ¬ v 66 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b613 : v 613 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b58 : ¬ v 58 := u2x0 (d4541 v h) (neg2 b174)
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b20 : v 20 := u3x2 h.g12.c1053 (neg2 b209) (neg2 b100)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b84 : v 84 := u2x1 h.g8.c689 (neg2 b122)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b507 : ¬ v 507 := u3x0 h.g29.c2544 (neg2 b371) b33
  have b74 : v 74 := u2x0 h.g11.c1011 (neg2 b66)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b348 : ¬ v 348 := u2x0 h.g21.c1849 (neg2 b66)
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b143 : ¬ v 143 := u2x0 h.g9.c789 (neg2 b91)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b140 : ¬ v 140 := u2x0 h.g9.c782 (neg2 b57)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b99 : ¬ v 99 := u5x0 (d4042 v h) (neg2 b29) (neg2 b27) (neg2 b244) (neg2 b174)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b352 : ¬ v 352 := u3x0 (d4340 v h) (neg2 b244) (neg2 b209)
  have b299 : ¬ v 299 := u3x1 h.g39.c3449 (neg2 b613) b37
  have b275 : ¬ v 275 := u3x1 h.g39.c3445 (neg2 b613) b33
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b323 : ¬ v 323 := u3x1 h.g29.c2569 (neg2 b510) b33
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b78 : ¬ v 78 := u2x1 h.g23.c2034 (neg2 b372)
  have b83 : ¬ v 83 := u2x1 h.g23.c2039 (neg2 b372)
  have b141 : ¬ v 141 := u2x0 h.g9.c783 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b2 : v 2 := u6x0 h.g9.c794 b140 b141 b142 b143 b144
  have b26 : v 26 := u6x0 h.g9.c822 b150 b151 b152 b153 b154
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b351 : ¬ v 351 := u3x0 h.g21.c1872 (neg2 b91) b9
  have b350 : ¬ v 350 := u3x0 h.g21.c1865 (neg2 b84) b9
  exact u6x6 h.g21.c1840 (neg2 b347) b348 b349 b350 b351 b352

theorem d4562 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 403 ∨ v 395 ∨ v 406 ∨ v 398 ∨ ¬ v 23 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b403 : ¬ v 403 := fun z => rejected (Or.inr (Or.inl z))
  have b395 : ¬ v 395 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u2x0 (d4522 v h) (neg2 b174)
  have b404 : ¬ v 404 := u2x0 h.g24.c2129 b59
  have b396 : ¬ v 396 := u2x0 h.g23.c2107 b59
  have b100 : v 100 := u2x1 h.g10.c912 (neg2 b174)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : v 21 := u3x2 h.g13.c1191 (neg2 b244) (neg2 b100)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b405 : ¬ v 405 := u2x0 h.g24.c2131 b275
  have b9 : v 9 := u5x0 h.g24.c2115 b395 b396 b397 b398
  have b13 : v 13 := u5x0 h.g24.c2137 b403 b404 b405 b406
  exact u4x4 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21) (neg2 b23)

theorem d4563 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 377 ∨ ¬ v 275 ∨ v 568 ∨ v 570 ∨ ¬ v 25 ∨ ¬ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b174 : v 174 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : v 91 := u2x0 (d4559 v h) (neg2 b174)
  have b208 : ¬ v 208 := u2x1 h.g41.c3857 (neg2 b174)
  have b206 : ¬ v 206 := u2x1 h.g41.c3855 (neg2 b174)
  have b205 : ¬ v 205 := u2x1 h.g41.c3854 (neg2 b174)
  have b207 : ¬ v 207 := u2x1 h.g41.c3856 (neg2 b174)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b27 : v 27 := u3x2 h.g10.c915 (neg2 b174) (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g42.c3896 (neg2 b174)
  have b241 : ¬ v 241 := u2x1 h.g42.c3895 (neg2 b174)
  have b240 : ¬ v 240 := u2x1 h.g41.c3894 (neg2 b174)
  have b243 : ¬ v 243 := u2x1 h.g42.c3897 (neg2 b174)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b29 : v 29 := u3x2 h.g13.c1192 (neg2 b244) (neg2 b101)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c60 (neg2 b9) (neg2 b25) (neg2 b29)
  have b567 : ¬ v 567 := u3x0 h.g34.c2969 (neg2 b377) b5
  have b569 : ¬ v 569 := u3x0 h.g34.c2984 (neg2 b275) b1
  exact u5x5 h.g33.c2958 (neg2 b91) b567 b568 b569 b570

end Cached8101.AsymSevenEight
