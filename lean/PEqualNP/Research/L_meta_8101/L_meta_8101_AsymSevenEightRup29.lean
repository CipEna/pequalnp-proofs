import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup28

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d14557 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 334 ∨ v 286 ∨ v 411 ∨ v 4 ∨ v 26 ∨ ¬ v 476 ∨ v 444 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14558 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 35 ∨ v 34 ∨ ¬ v 36 ∨ v 81 ∨ v 9 ∨ ¬ v 5 ∨ ¬ v 476 ∨ v 232 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b285 : v 285 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b95 : ¬ v 95 := u3x1 h.g15.c1369 (neg2 b285) b34
  have b15 : ¬ v 15 := u9x1 (d14407 v h) (neg2 b96) (neg2 b36) (neg2 b35) (neg2 b5) b80 (neg2 b76) b232 (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  exact u6x6 (d9880 v h) b81 (neg2 b57) b248 b249 b9 b247

theorem d14559 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 101 ∨ v 34 ∨ ¬ v 508 ∨ v 9 ∨ v 90 ∨ v 89 ∨ v 4 ∨ ¬ v 5 ∨ v 154 ∨ ¬ v 102 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 444 ∨ v 232 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b65 : ¬ v 65 := u5x0 (d14191 v h) (neg2 b27) (neg2 b508) (neg2 b35) (neg2 b476)
  have b78 : v 78 := u9x0 (d14553 v h) (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b575 : ¬ v 575 := u2x0 h.g34.c3043 (neg2 b78)
  have b591 : ¬ v 591 := u2x0 h.g36.c3208 (neg2 b78)
  have b14 : v 14 := u12x2 (d14177 v h) (neg2 b78) (neg2 b101) (neg2 b102) b575 b90 b89 b576 (neg2 b27) (neg2 b35) (neg2 b62) (neg2 b93)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b285 : ¬ v 285 := u10x0 (d14558 v h) (neg2 b35) b34 (neg2 b36) b81 b9 (neg2 b5) (neg2 b476) b232 (neg2 b69)
  have b333 : v 333 := u9x5 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 (neg2 b85) b285 b330 b282
  have b414 : v 414 := u7x4 (d12166 v h) (neg2 b78) b286 b4 b285 (neg2 b85) b282
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  exact u3x3 h.g26.c2314 (neg2 b445) (neg2 b311) b23

theorem d14563 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 443 ∨ v 340 ∨ v 292 ∨ v 339 ∨ v 291 ∨ ¬ v 62 ∨ v 444 ∨ ¬ v 85 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d14564 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 443 ∨ v 340 ∨ v 292 ∨ v 339 ∨ v 291 ∨ ¬ v 62 ∨ v 444 ∨ ¬ v 85 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d14565 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 443 ∨ v 369 ∨ v 24 ∨ v 340 ∨ ¬ v 101 ∨ v 608 ∨ v 339 ∨ v 90 ∨ ¬ v 62 ∨ v 444 ∨ v 607 ∨ ¬ v 85 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b335 : ¬ v 335 := u7x4 (d10081 v h) b6 (neg2 b85) b340 b337 b339 b336
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b317 : ¬ v 317 := u3x1 h.g26.c2315 (neg2 b445) b24
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d14566 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 63 ∨ v 9 ∨ v 7 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  exact u4x4 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52) (neg2 b53)

theorem d14567 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u8x0 (d14545 v h) (neg2 b21) (neg2 b476) b444 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b5 : v 5 := u9x0 (d14555 v h) (neg2 b21) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b18 : v 18 := u13x0 (d14556 v h) (neg2 b5) b99 (neg2 b102) (neg2 b21) (neg2 b27) b373 (neg2 b476) b444 b33 b8 b6 (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b63 : v 63 := u9x0 (d14484 v h) b10 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b620 : ¬ v 620 := u5x0 (d14395 v h) (neg2 b63) (neg2 b21) (neg2 b62) (neg2 b20)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b77 : v 77 := u2x0 h.g18.c1655 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b232 : ¬ v 232 := u2x0 h.g13.c1117 b87
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : v 508 := u10x2 (d13573 v h) b411 (neg2 b63) b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b208 : ¬ v 208 := u10x0 (d14557 v h) b334 b286 b411 b4 b26 (neg2 b476) b444 (neg2 b85) (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b35 : ¬ v 35 := u17x0 (d14559 v h) (neg2 b101) b34 (neg2 b508) b9 b90 b89 b4 (neg2 b5) b154 (neg2 b102) (neg2 b27) (neg2 b476) b444 b232 (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b78 : ¬ v 78 := u10x0 (d6357 v h) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19
  have b24 : ¬ v 24 := u8x2 (d14326 v h) (neg2 b2) b81 (neg2 b21) (neg2 b57) b248 (neg2 b18) b247
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b41 : ¬ v 41 := u9x0 (d11921 v h) (neg2 b16) b268 (neg2 b21) b267 (neg2 b3) (neg2 b17) b81 (neg2 b76)
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b443 : ¬ v 443 := u3x0 h.g26.c2298 (neg2 b382) b24
  have b378 : v 378 := u10x0 (d14563 v h) b443 b340 b292 b339 b291 (neg2 b62) b444 (neg2 b85) b6
  have b379 : v 379 := u10x0 (d14564 v h) b443 b340 b292 b339 b291 (neg2 b62) b444 (neg2 b85) b6
  have b83 : v 83 := u14x0 (d14565 v h) b443 b369 b24 b340 (neg2 b101) b608 b339 b90 (neg2 b62) b444 b607 (neg2 b85) b6
  have b592 : ¬ v 592 := u2x0 h.g36.c3222 (neg2 b83)
  have b277 : ¬ v 277 := u3x0 h.g15.c1311 (neg2 b83) b49
  have b275 : v 275 := u9x0 (d14566 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b7 (neg2 b21) b59 (neg2 b20)
  have b279 : v 279 := u8x3 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) (neg2 b69) b280 b276 b277
  have b542 : v 542 := u5x1 (d8416 v h) (neg2 b275) b1 b540 (neg2 b84)
  have b104 : ¬ v 104 := u4x2 (d10469 v h) b49 (neg2 b275) b620
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b91 : ¬ v 91 := u3x1 h.g15.c1320 (neg2 b279) b1
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b58 : v 58 := u11x2 (d14156 v h) b7 (neg2 b38) (neg2 b36) b208 b49 b41 (neg2 b378) (neg2 b62) b91 (neg2 b69)
  have b355 : v 355 := u5x2 (d10098 v h) b97 b354 (neg2 b353) b358
  exact u3x3 h.g21.c1903 (neg2 b355) (neg2 b58) b11

theorem d14568 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b411 : v 411 := u9x0 (d14567 v h) (neg2 b21) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b61 : ¬ v 61 := u9x3 (d14480 v h) (neg2 b21) (neg2 b411) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  exact u2x2 h.g26.c2275 b377 b61

theorem d14569 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 382 ∨ ¬ v 377 ∨ v 16 ∨ ¬ v 24 ∨ ¬ v 19 ∨ v 6 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b48 : v 48 := u2x1 h.g25.c2270 (neg2 b441)
  exact u4x4 h.g4.c382 (neg2 b19) (neg2 b24) (neg2 b43) (neg2 b48)

theorem d14570 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 411 ∨ v 18 ∨ v 21 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 444 ∨ v 257 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b19 : v 19 := u8x3 (d14547 v h) b18 b576 b411 (neg2 b62) b444 b8 (neg2 b69)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  exact u3x3 h.g26.c2314 (neg2 b445) (neg2 b311) b23

theorem d14571 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 508 ∨ v 5 ∨ v 18 ∨ v 21 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b58 : v 58 := u10x0 (d14242 v h) b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b1 : v 1 := u6x2 (d14030 v h) (neg2 b58) b9 b508 b33 (neg2 b84)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d14572 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 35 ∨ v 508 ∨ v 5 ∨ v 18 ∨ v 21 ∨ ¬ v 476 ∨ v 444 ∨ v 33 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b31 : ¬ v 31 := u16x1 (d14551 v h) b35 b79 b192 b339 b291 b119 b123 b118 b5 (neg2 b102) (neg2 b62) b444 b33 b25 (neg2 b84)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  exact u3x3 h.g28.c2432 (neg2 b476) (neg2 b65) b31

theorem d14573 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 411 ∨ v 18 ∨ v 544 ∨ v 444 ∨ ¬ v 85 ∨ v 6 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g31.c2738 (neg2 b546) (neg2 b335) b6

theorem d14574 (v : Nat → Prop) (h : Inputs v) : v 147 ∨ ¬ v 4 ∨ v 5 ∨ v 149 ∨ v 18 ∨ v 100 ∨ ¬ v 62 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b147 : ¬ v 147 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  have b79 : ¬ v 79 := u6x0 (d9813 v h) (neg2 b73) b149 b147 b148 b18
  have b183 : v 183 := u6x3 (d9837 v h) (neg2 b78) (neg2 b72) b184 b182 b6
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d14575 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ v 5 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u8x0 (d14568 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b508 : ¬ v 508 := u11x0 (d14570 v h) b411 b18 b21 (neg2 b27) (neg2 b476) b444 b257 (neg2 b20) (neg2 b17) (neg2 b69)
  have b35 : ¬ v 35 := u13x0 (d14571 v h) b508 b5 b18 b21 (neg2 b27) (neg2 b476) b444 b33 (neg2 b20) b25 b6 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b19 : v 19 := u12x0 (d14572 v h) b35 b508 b5 b18 b21 (neg2 b476) b444 b33 b25 b6 (neg2 b69)
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b147 : v 147 := u9x0 (d14574 v h) (neg2 b4) b5 b149 b18 b100 (neg2 b62) b6 (neg2 b69)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : ¬ v 30 := u4x3 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b58 : v 58 := u6x0 (d9793 v h) (neg2 b74) b119 b117 b25 b118
  have b81 : ¬ v 81 := u6x0 (d9797 v h) (neg2 b75) b124 b33 b123 b122
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b218 : v 218 := u13x1 (d13705 v h) b88 (neg2 b3) b253 b8 b21 b80 (neg2 b73) (neg2 b72) b81 (neg2 b29) (neg2 b17) (neg2 b69)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d14576 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u8x0 (d14568 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b411 : v 411 := u10x0 (d14575 v h) b5 b18 (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  exact u4x4 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27) (neg2 b30)

theorem d14577 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 1 ∨ v 508 ∨ v 9 ∨ ¬ v 5 ∨ ¬ v 36 ∨ v 575 ∨ v 443 ∨ v 21 ∨ v 373 ∨ ¬ v 62 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  exact u7x7 (d13534 v h) b63 b33 b9 b540 b373 b1 (neg2 b84)

theorem d14578 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 340 ∨ v 292 ∨ v 1 ∨ v 508 ∨ v 9 ∨ v 149 ∨ ¬ v 36 ∨ v 18 ∨ v 159 ∨ v 373 ∨ ¬ v 62 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b78 : ¬ v 78 := u10x0 (d6357 v h) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19
  have b379 : v 379 := u10x0 (d14564 v h) b443 b340 b292 b339 b291 (neg2 b62) b444 (neg2 b85) b6
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b540 : v 540 := u8x4 (d12961 v h) b33 b9 (neg2 b379) b508 b373 b1 (neg2 b84)
  exact u3x3 h.g31.c2682 (neg2 b540) (neg2 b62) b7

theorem d14579 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ ¬ v 5 ∨ v 18 ∨ v 21 ∨ ¬ v 27 ∨ v 373 ∨ ¬ v 476 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b508 : ¬ v 508 := u11x0 (d14570 v h) b411 b18 b21 (neg2 b27) (neg2 b476) b444 b257 (neg2 b20) (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b35 : ¬ v 35 := u15x0 (d14577 v h) b1 b508 b9 (neg2 b5) (neg2 b36) b575 b443 b21 b373 (neg2 b62) b444 b33 (neg2 b20) (neg2 b69)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b19 : v 19 := u17x0 (d14578 v h) b340 b292 b1 b508 b9 b149 (neg2 b36) b18 b159 b373 (neg2 b62) b444 b33 (neg2 b20) b6 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b63 : v 63 := u7x0 (d13534 v h) b33 b9 b540 b373 b1 (neg2 b84)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14580 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u8x0 (d14568 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b5 : v 5 := u9x0 (d14576 v h) b18 (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b411 : v 411 := u12x0 (d14579 v h) (neg2 b5) b18 b21 (neg2 b27) b373 (neg2 b476) b444 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b82 : ¬ v 82 := u2x1 h.g24.c2164 (neg2 b411)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b83 : ¬ v 83 := u2x1 h.g24.c2165 (neg2 b411)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d14581 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u8x0 (d14568 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b208 : ¬ v 208 := u9x0 (d14546 v h) b5 b328 b280 (neg2 b476) b444 b25 b138 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u8x0 (d14580 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b58 : v 58 := u10x0 (d14242 v h) b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b95 : ¬ v 95 := u11x0 (d14169 v h) b325 b277 (neg2 b58) (neg2 b102) b89 (neg2 b137) b324 b276 b33 (neg2 b69)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b218 : v 218 := u13x1 (d13705 v h) b88 (neg2 b3) b253 b8 b21 b80 (neg2 b73) (neg2 b72) b81 (neg2 b29) (neg2 b17) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  exact u8x8 (d14259 v h) (neg2 b101) b1 (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)

theorem d14582 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 253 ∨ v 248 ∨ ¬ v 29 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 476 ∨ v 88 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b218 : v 218 := u13x1 (d13705 v h) b88 (neg2 b3) b253 b8 b21 b80 (neg2 b73) (neg2 b72) b81 (neg2 b29) (neg2 b17) (neg2 b69)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d14583 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u8x0 (d14580 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u8x0 (d14568 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u9x0 (d14546 v h) b5 b328 b280 (neg2 b476) b444 b25 b138 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u9x0 (d14581 v h) b5 (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b81 : v 81 := u11x0 (d14582 v h) b253 b248 (neg2 b29) (neg2 b18) b21 (neg2 b476) b88 (neg2 b20) (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u6x6 (d10035 v h) b89 (neg2 b299) b301 b300 b303 b304

theorem d14584 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 411 ∨ ¬ v 5 ∨ v 1 ∨ v 90 ∨ v 89 ∨ v 4 ∨ v 21 ∨ ¬ v 27 ∨ v 373 ∨ ¬ v 476 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ v 232 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b208 : ¬ v 208 := u10x0 (d14557 v h) b334 b286 b411 b4 b26 (neg2 b476) b444 (neg2 b85) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b78 : v 78 := u9x0 (d14553 v h) (neg2 b35) b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92
  have b508 : ¬ v 508 := u17x3 (d14559 v h) (neg2 b35) (neg2 b101) b34 b9 b90 b89 b4 (neg2 b5) b154 (neg2 b102) (neg2 b27) (neg2 b476) b444 b232 (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b575 : ¬ v 575 := u2x0 h.g34.c3043 (neg2 b78)
  exact u15x15 (d14577 v h) (neg2 b35) b1 b508 b9 (neg2 b5) (neg2 b36) b575 b443 b21 b373 (neg2 b62) b444 b33 (neg2 b20) (neg2 b69)

theorem d14585 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 5 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 27 ∨ v 373 ∨ ¬ v 476 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b63 : v 63 := u16x2 (d14470 v h) b7 (neg2 b14) b243 (neg2 b5) b1 b373 (neg2 b27) b80 (neg2 b62) b544 (neg2 b57) b33 b8 b138 (neg2 b69)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b81 : v 81 := u11x0 (d14582 v h) b253 b248 (neg2 b29) (neg2 b18) b21 (neg2 b476) b88 (neg2 b20) (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b337 : ¬ v 337 := u3x0 h.g20.c1772 (neg2 b81) b35
  have b289 : ¬ v 289 := u3x0 h.g16.c1400 (neg2 b81) b35
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d14586 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b232 : ¬ v 232 := u2x0 h.g13.c1117 b87
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b21 : ¬ v 21 := u8x0 (d14568 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b18 : v 18 := u8x0 (d14580 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b5 : v 5 := u8x0 (d14583 v h) (neg2 b27) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b35 : v 35 := u12x0 (d14585 v h) (neg2 b5) (neg2 b18) b21 (neg2 b27) b373 (neg2 b476) b444 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b411 : v 411 := u17x1 (d14584 v h) (neg2 b35) (neg2 b5) b1 b90 b89 b4 b21 (neg2 b27) b373 (neg2 b476) b444 b33 (neg2 b20) b232 (neg2 b17) (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b154 : v 154 := u9x4 (d14553 v h) b78 (neg2 b35) b26 b34 b159 (neg2 b27) (neg2 b62) b92
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  exact u5x5 (d10320 v h) (neg2 b99) b8 b208 b207 b206

theorem d14587 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 78 ∨ v 18 ∨ v 444 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 17 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  exact u8x8 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18 (neg2 b19)

theorem d14588 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 16 ∨ v 159 ∨ v 149 ∨ v 340 ∨ v 292 ∨ v 411 ∨ v 243 ∨ v 213 ∨ ¬ v 36 ∨ v 80 ∨ ¬ v 62 ∨ v 444 ∨ v 257 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  have b19 : v 19 := u10x9 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b21 : ¬ v 21 := u9x0 (d14587 v h) (neg2 b19) (neg2 b78) b18 b444 (neg2 b3) b6 (neg2 b17) b60
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b147 : v 147 := u9x0 (d14574 v h) (neg2 b4) b5 b149 b18 b100 (neg2 b62) b6 (neg2 b69)
  have b157 : v 157 := u6x4 (d9821 v h) (neg2 b81) (neg2 b75) b158 b159 b34
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d14591 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 612 ∨ v 7 ∨ v 90 ∨ v 89 ∨ ¬ v 18 ∨ v 94 ∨ v 366 ∨ v 318 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  exact u14x14 (d13910 v h) b94 b90 b89 b612 (neg2 b2) b367 b319 b366 b318 (neg2 b57) b80 b7 (neg2 b18) (neg2 b69)

theorem d14595 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 63 ∨ v 9 ∨ v 37 ∨ ¬ v 21 ∨ v 7 ∨ v 59 ∨ v 33 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b275 : v 275 := u9x0 (d14566 v h) (neg2 b379) (neg2 b378) (neg2 b63) b9 b7 (neg2 b21) b59 (neg2 b20)
  have b323 : ¬ v 323 := u6x0 (d9495 v h) (neg2 b275) b33 b37 b9 (neg2 b379)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b397 : v 397 := u5x3 (d9721 v h) (neg2 b63) (neg2 b379) b9 b398
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d14596 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 18 ∨ ¬ v 36 ∨ v 94 ∨ v 59 ∨ v 80 ∨ ¬ v 62 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b612 : ¬ v 612 := u11x3 (d11598 v h) (neg2 b62) b9 (neg2 b21) b7 (neg2 b20) b1 (neg2 b84) b507 b539 (neg2 b17)
  have b63 : v 63 := u9x0 (d14484 v h) b10 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b378 : v 378 := u13x0 (d14591 v h) b612 b7 b90 b89 (neg2 b18) b94 b366 b318 (neg2 b57) b80 (neg2 b2) (neg2 b69)
  have b379 : ¬ v 379 := u10x0 (d14595 v h) (neg2 b378) (neg2 b63) b9 b37 (neg2 b21) b7 b59 b33 (neg2 b20)
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  exact u14x14 (d13910 v h) b94 b90 b89 b612 (neg2 b2) b367 b319 b366 b318 (neg2 b57) b80 b7 (neg2 b18) (neg2 b69)

theorem d14597 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b27 : ¬ v 27 := u7x0 (d14586 v h) (neg2 b476) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b36 : v 36 := u4x1 (d8494 v h) (neg2 b62) b27 b172
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b18 : v 18 := u17x0 (d14588 v h) (neg2 b16) b159 b149 b340 b292 b411 b243 b213 (neg2 b36) b80 (neg2 b62) b444 b257 (neg2 b20) (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b21 : ¬ v 21 := u11x0 (d14596 v h) (neg2 b18) (neg2 b36) b94 b59 b80 (neg2 b62) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b40 : v 40 := u9x0 (d14185 v h) (neg2 b102) (neg2 b81) b90 b89 b612 b369 b321 (neg2 b62)
  have b37 : v 37 := u11x4 (d12208 v h) b373 (neg2 b378) b7 (neg2 b137) b33 b612 b508 b34 (neg2 b102) (neg2 b69)
  have b10 : v 10 := u10x3 (d14451 v h) b4 b508 (neg2 b379) (neg2 b62) b544 b507 b8 (neg2 b85) b60
  exact u4x4 h.g3.c249 (neg2 b10) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d14598 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 377 ∨ v 5 ∨ v 1 ∨ ¬ v 62 ∨ v 476 ∨ v 25 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b374 : ¬ v 374 := u7x0 (d12362 v h) b1 b475 b7 b540 b476 (neg2 b84)
  have b323 : ¬ v 323 := u7x0 (d7637 v h) b476 b540 b7 (neg2 b84) b25 b1
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d14599 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 99 ∨ v 5 ∨ ¬ v 4 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 62 ∨ v 10 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 25 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b508 : ¬ v 508 := u5x3 (d10492 v h) b443 b444 (neg2 b243) (neg2 b173)
  have b576 : v 576 := u8x1 (d14547 v h) b18 b411 b19 (neg2 b62) b444 b8 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b7 : v 7 := u8x0 (d14598 v h) (neg2 b377) b5 b1 (neg2 b62) b476 b25 (neg2 b84)
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b253 : v 253 := u6x5 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d14600 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 5 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u18x0 (d14599 v h) b99 b5 (neg2 b4) b411 (neg2 b36) (neg2 b62) b10 (neg2 b21) b18 b476 b444 b33 b8 (neg2 b20) b25 b92 (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b78 : v 78 := u17x10 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b38) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b19 : ¬ v 19 := u9x1 (d14587 v h) (neg2 b21) (neg2 b78) b18 b444 (neg2 b3) b6 (neg2 b17) b60
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b100 : v 100 := u9x5 (d14574 v h) b147 (neg2 b4) b5 b149 b18 (neg2 b62) b6 (neg2 b69)
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d14601 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b208 : ¬ v 208 := u13x0 (d14600 v h) b5 b411 (neg2 b36) (neg2 b62) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b576 : v 576 := u8x1 (d14547 v h) b18 b411 b19 (neg2 b62) b444 b8 (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b7 : v 7 := u8x0 (d14598 v h) (neg2 b377) b5 b1 (neg2 b62) b476 b25 (neg2 b84)
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b35 : v 35 := u12x0 (d14086 v h) (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  exact u10x10 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91

theorem d14602 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 99 ∨ ¬ v 94 ∨ v 26 ∨ ¬ v 5 ∨ v 1 ∨ ¬ v 62 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 475 ∨ v 153 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b378 : ¬ v 378 := u8x6 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b84)
  exact u2x2 h.g27.c2403 b378 (neg2 b78)

theorem d14603 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 58 ∨ ¬ v 102 ∨ ¬ v 208 ∨ v 1 ∨ ¬ v 62 ∨ ¬ v 27 ∨ v 18 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b378 : ¬ v 378 := u8x6 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b84)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b38 : ¬ v 38 := u17x2 (d14033 v h) (neg2 b208) (neg2 b27) (neg2 b102) (neg2 b20) b343 b342 b295 b294 (neg2 b73) b78 b475 (neg2 b85) b18 b8 b476 (neg2 b173)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d14604 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 5 ∨ v 1 ∨ ¬ v 36 ∨ ¬ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b243 : ¬ v 243 := u13x0 (d14602 v h) b99 (neg2 b94) b26 (neg2 b5) b1 (neg2 b62) (neg2 b21) b18 b476 b475 b153 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b58 : ¬ v 58 := u8x1 (d14220 v h) b1 b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b7 : v 7 := u15x0 (d14603 v h) b58 (neg2 b102) (neg2 b208) b1 (neg2 b62) (neg2 b27) b18 b476 b33 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d14605 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ v 1 ∨ ¬ v 62 ∨ v 476 ∨ v 475 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d14606 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ ¬ v 36 ∨ ¬ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b5 : v 5 := u12x0 (d14601 v h) b411 (neg2 b36) (neg2 b62) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b208 : ¬ v 208 := u16x0 (d14604 v h) (neg2 b5) b1 (neg2 b36) (neg2 b62) (neg2 b27) (neg2 b21) b18 b476 b444 b33 b8 (neg2 b20) b25 b6 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b7 : v 7 := u7x0 (d14605 v h) (neg2 b378) b1 (neg2 b62) b476 b475 (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d14607 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 123 ∨ v 58 ∨ v 78 ∨ ¬ v 36 ∨ ¬ v 62 ∨ ¬ v 27 ∨ v 18 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b7 : ¬ v 7 := u17x10 (d14036 v h) (neg2 b208) (neg2 b20) b343 b342 b295 b294 (neg2 b75) (neg2 b73) b58 b78 b18 b8 b476 b33 b123 (neg2 b69)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d14608 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 61 ∨ ¬ v 411 ∨ ¬ v 36 ∨ ¬ v 62 ∨ ¬ v 27 ∨ v 10 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 25 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b208 : ¬ v 208 := u15x0 (d14607 v h) b123 b58 b78 (neg2 b36) (neg2 b62) (neg2 b27) b18 b476 b33 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  exact u11x11 (d14475 v h) b243 b18 b118 (neg2 b29) b10 (neg2 b21) (neg2 b411) (neg2 b61) b25 b92 (neg2 b69)

theorem d14609 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b411 : v 411 := u11x0 (d14606 v h) (neg2 b36) (neg2 b62) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b91 : v 91 := u16x0 (d14608 v h) (neg2 b61) (neg2 b411) (neg2 b36) (neg2 b62) (neg2 b27) b10 (neg2 b21) b18 b476 b33 b8 (neg2 b20) b25 b92 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b243 : ¬ v 243 := u3x0 (d14542 v h) (neg2 b91) (neg2 b173)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b29 : ¬ v 29 := u10x6 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 b153 (neg2 b74) (neg2 b73)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  exact u3x3 h.g12.c1044 (neg2 b208) (neg2 b91) b7

theorem d14610 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b36 : ¬ v 36 := u10x0 (d14609 v h) (neg2 b62) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  exact u11x11 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)

theorem d14611 (v : Nat → Prop) (h : Inputs v) : v 99 ∨ v 78 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 73 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ ¬ v 20 ∨ v 92 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : ¬ v 99 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d14612 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 539 ∨ ¬ v 576 ∨ ¬ v 29 ∨ ¬ v 95 ∨ v 123 ∨ ¬ v 36 ∨ ¬ v 94 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b354 : ¬ v 354 := u2x0 h.g21.c1893 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b306 : ¬ v 306 := u2x0 h.g17.c1521 (neg2 b65)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b307 : ¬ v 307 := u2x0 h.g17.c1530 (neg2 b64)
  have b355 : ¬ v 355 := u2x0 h.g21.c1902 (neg2 b64)
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b99 : v 99 := u14x0 (d14611 v h) b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148
  have b310 : ¬ v 310 := u3x0 h.g17.c1554 (neg2 b99) b12
  have b358 : ¬ v 358 := u3x0 h.g21.c1926 (neg2 b99) b12
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10102 v h) b38 (neg2 b95) b354 b355 b358
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b58 : ¬ v 58 := u2x1 h.g31.c2678 (neg2 b540)
  have b119 : v 119 := u6x2 (d9793 v h) b58 (neg2 b74) b117 b25 b118
  have b124 : v 124 := u6x2 (d9796 v h) b58 (neg2 b75) b33 b123 b122
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b40 : v 40 := u2x1 h.g8.c697 (neg2 b124)
  exact u4x4 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35) (neg2 b40)

theorem d14613 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 65 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 254 ∨ ¬ v 36 ∨ v 297 ∨ v 345 ∨ ¬ v 27 ∨ v 10 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 85 ∨ v 92 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b99 : ¬ v 99 := u10x0 (d14011 v h) b28 b218 (neg2 b65) b297 b345 b475 (neg2 b85) b8 b476
  have b78 : ¬ v 78 := u6x0 (d9885 v h) (neg2 b72) b254 b10 b252 b253
  exact u14x14 (d14611 v h) b99 b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148

theorem d14614 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 5 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b508 : ¬ v 508 := u5x3 (d10492 v h) b443 b444 (neg2 b243) (neg2 b173)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b544 : ¬ v 544 := u16x0 (d14612 v h) b539 (neg2 b576) (neg2 b29) (neg2 b95) b123 (neg2 b36) (neg2 b94) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b14 : v 14 := u19x0 (d14613 v h) (neg2 b65) (neg2 b35) (neg2 b29) b254 (neg2 b36) b297 b345 (neg2 b27) b10 (neg2 b21) b18 b476 b8 (neg2 b20) b475 (neg2 b85) b92 b148
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b7 : v 7 := u7x2 (d13608 v h) b13 (neg2 b65) b62 b1 b475 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b379 : ¬ v 379 := u8x2 (d12961 v h) b33 b9 b508 b540 b373 b1 (neg2 b84)
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  exact u2x2 h.g29.c2532 b379 (neg2 b81)

theorem d14615 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 5 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b102 : v 102 := u12x0 (d14614 v h) b5 (neg2 b36) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b544 : ¬ v 544 := u16x0 (d14612 v h) b539 (neg2 b576) (neg2 b29) (neg2 b95) b123 (neg2 b36) (neg2 b94) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b58 : ¬ v 58 := u8x1 (d13953 v h) b1 (neg2 b65) b328 b280 b279 b327 (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b24 : ¬ v 24 := u4x1 h.g4.c333 (neg2 b21) (neg2 b29) (neg2 b32)
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b78 : ¬ v 78 := u10x0 (d6357 v h) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19
  exact u6x6 (d9812 v h) b78 (neg2 b73) b149 b147 b148 b18

theorem d14616 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 149 ∨ ¬ v 102 ∨ v 123 ∨ ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b34 : v 34 := u9x5 (d14021 v h) (neg2 b544) b158 (neg2 b20) b159 b149 (neg2 b36) b18 b148
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b373 : ¬ v 373 := u8x0 (d13069 v h) (neg2 b34) (neg2 b64) b123 b33 (neg2 b2) b124 (neg2 b75)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b9 : v 9 := u10x0 (d14088 v h) b373 (neg2 b102) b33 b612 (neg2 b379) b508 b475 b476 b25
  have b1 : v 1 := u7x5 (d13827 v h) (neg2 b58) (neg2 b378) b476 b475 b7 (neg2 b84)
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17) (neg2 b21)

theorem d14617 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 7 ∨ v 1 ∨ ¬ v 378 ∨ v 476 ∨ v 475 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : ¬ v 64 := u2x1 h.g13.c1147 b75
  have b59 : ¬ v 59 := u2x1 h.g13.c1142 b75
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d14618 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 78 ∨ v 1 ∨ v 149 ∨ v 124 ∨ v 123 ∨ ¬ v 36 ∨ ¬ v 378 ∨ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b73 : ¬ v 73 := u6x1 (d9812 v h) b78 b149 b147 b148 b18
  have b64 : ¬ v 64 := u2x1 h.g10.c871 b73
  have b59 : ¬ v 59 := u2x1 h.g10.c866 b73
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d14619 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 1 ∨ v 149 ∨ v 159 ∨ v 124 ∨ v 123 ∨ ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 475 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : v 7 := u14x0 (d14618 v h) b78 b1 b149 b124 b123 (neg2 b36) (neg2 b378) b18 b476 b33 (neg2 b20) b475 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  exact u12x12 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148

theorem d14620 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b102 : v 102 := u12x0 (d14614 v h) b5 (neg2 b36) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b243 : ¬ v 243 := u12x0 (d14615 v h) b5 (neg2 b36) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u13x0 (d14616 v h) b149 (neg2 b102) b123 (neg2 b36) (neg2 b378) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b78 : v 78 := u16x0 (d14619 v h) b1 b149 b159 b124 b123 (neg2 b36) (neg2 b378) (neg2 b21) b18 b476 b33 (neg2 b20) b475 b92 (neg2 b69)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b19 : ¬ v 19 := u9x1 (d14587 v h) (neg2 b21) (neg2 b78) b18 b444 (neg2 b3) b6 (neg2 b17) b60
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b58 : ¬ v 58 := u8x1 (d13953 v h) b1 (neg2 b65) b328 b280 b279 b327 (neg2 b84)
  have b35 : v 35 := u12x0 (d14086 v h) (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b340 : ¬ v 340 := u3x0 h.g20.c1789 (neg2 b98) b5
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d14621 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 544 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b5 : v 5 := u11x0 (d14620 v h) (neg2 b36) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b539 : ¬ v 539 := u3x0 h.g30.c2674 (neg2 b379) b9
  exact u16x16 (d14612 v h) (neg2 b544) b539 (neg2 b576) (neg2 b29) (neg2 b95) b123 (neg2 b36) (neg2 b94) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)

theorem d14622 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b243 : ¬ v 243 := u12x0 (d14621 v h) (neg2 b544) (neg2 b36) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b123 : v 123 := u13x3 (d14616 v h) (neg2 b544) b149 (neg2 b102) (neg2 b36) (neg2 b378) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  exact u3x3 h.g12.c1044 (neg2 b208) (neg2 b91) b7

theorem d14623 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 62 ∨ ¬ v 27 ∨ v 10 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 25 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b19 : ¬ v 19 := u3x1 (d11414 v h) (neg2 b243) (neg2 b173)
  have b91 : ¬ v 91 := u3x1 (d14542 v h) (neg2 b243) (neg2 b173)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b7 : ¬ v 7 := u4x1 (d13871 v h) (neg2 b95) (neg2 b5) (neg2 b173)
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b124 : v 124 := u17x8 (d13973 v h) (neg2 b36) (neg2 b13) b25 (neg2 b576) (neg2 b208) b475 (neg2 b20) (neg2 b378) b7 b19 b18 b8 b476 b33 b91 (neg2 b69)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b102 : ¬ v 102 := u2x1 h.g8.c696 (neg2 b124)
  have b254 : v 254 := u19x4 (d14613 v h) b14 (neg2 b65) (neg2 b35) (neg2 b29) (neg2 b36) b297 b345 (neg2 b27) b10 (neg2 b21) b18 b476 b8 (neg2 b20) b475 (neg2 b85) b92 b148
  exact u2x2 h.g14.c1219 (neg2 b254) b102

theorem d14624 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 149 ∨ v 159 ∨ v 124 ∨ v 1 ∨ ¬ v 36 ∨ ¬ v 208 ∨ v 62 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b78 : v 78 := u16x0 (d14619 v h) b1 b149 b159 b124 b123 (neg2 b36) (neg2 b378) (neg2 b21) b18 b476 b33 (neg2 b20) b475 b92 (neg2 b69)
  have b19 : ¬ v 19 := u9x1 (d14587 v h) (neg2 b21) (neg2 b78) b18 b444 (neg2 b3) b6 (neg2 b17) b60
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b13 : ¬ v 13 := u17x1 (d13973 v h) (neg2 b36) b25 (neg2 b576) (neg2 b208) b475 (neg2 b20) (neg2 b378) b124 b7 b19 b18 b8 b476 b33 b91 (neg2 b69)
  exact u7x7 (d13608 v h) b13 (neg2 b65) b7 b62 b1 b475 (neg2 b84)

theorem d14625 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u11x0 (d14620 v h) (neg2 b36) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b544 : ¬ v 544 := u11x0 (d14622 v h) (neg2 b36) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b243 : ¬ v 243 := u18x0 (d14623 v h) (neg2 b4) (neg2 b5) (neg2 b36) (neg2 b208) b62 (neg2 b27) b10 (neg2 b21) b18 b476 b444 b33 b8 (neg2 b20) b25 b92 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b7 : v 7 := u15x0 (d14624 v h) b149 b159 b124 b1 (neg2 b36) (neg2 b208) b62 (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b336 : ¬ v 336 := u3x0 h.g20.c1764 (neg2 b75) b35
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d14626 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 508 ∨ v 36 ∨ v 476 ∨ v 33 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b477 : ¬ v 477 := u3x0 h.g28.c2435 (neg2 b275) b25
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  exact u5x5 (d10124 v h) b36 (neg2 b341) b509 b508 b507

theorem d14627 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 374 ∨ v 375 ∨ ¬ v 34 ∨ ¬ v 377 ∨ ¬ v 64 ∨ v 124 ∨ v 33 ∨ ¬ v 2 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b373 : v 373 := u5x4 (d10304 v h) b5 (neg2 b377) b374 b375
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  exact u8x8 (d13069 v h) (neg2 b373) (neg2 b34) (neg2 b64) b123 b33 (neg2 b2) b124 (neg2 b75)

theorem d14628 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 36 ∨ ¬ v 378 ∨ ¬ v 27 ∨ v 10 ∨ ¬ v 21 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b323 : ¬ v 323 := u6x0 (d13844 v h) b508 b36 b25 b476 b33
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b275 : ¬ v 275 := u6x0 (d14626 v h) b508 b36 b476 b33 b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b5 : v 5 := u10x0 (d14627 v h) b374 b375 (neg2 b34) (neg2 b377) (neg2 b64) b124 b33 (neg2 b2) (neg2 b173)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d14629 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 16 ∨ ¬ v 74 ∨ v 78 ∨ v 58 ∨ ¬ v 75 ∨ v 91 ∨ ¬ v 4 ∨ v 154 ∨ v 124 ∨ ¬ v 27 ∨ v 33 ∨ v 25 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b32 : v 32 := u2x1 h.g8.c683 (neg2 b119)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : ¬ v 26 := u4x2 h.g2.c209 (neg2 b4) (neg2 b16) (neg2 b32)
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d14630 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 78 ∨ v 7 ∨ v 91 ∨ ¬ v 4 ∨ v 36 ∨ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 192 ∨ v 476 ∨ v 33 ∨ v 8 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b268 : ¬ v 268 := u2x0 h.g14.c1258 b95
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b76 : v 76 := u2x0 h.g14.c1286 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b77 : v 77 := u2x0 h.g18.c1658 (neg2 b65)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b35 : ¬ v 35 := u14x0 (d14629 v h) (neg2 b16) (neg2 b74) b78 b58 (neg2 b75) b91 (neg2 b4) b154 b124 (neg2 b27) b33 b25 b153
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b508 : v 508 := u9x2 (d13517 v h) b36 b34 (neg2 b378) b8 b476 b475 b507 b60
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b41 : ¬ v 41 := u9x0 (d11921 v h) (neg2 b16) b268 (neg2 b21) b267 (neg2 b3) (neg2 b17) b81 (neg2 b76)
  have b49 : ¬ v 49 := u9x0 (d11920 v h) (neg2 b16) b273 (neg2 b21) b272 (neg2 b3) (neg2 b17) b81 (neg2 b77)
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  exact u4x4 (d9756 v h) b62 b25 b481 b482

theorem d14631 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 91 ∨ v 544 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 208 ∨ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b576 : ¬ v 576 := u16x0 (d14630 v h) b78 b7 b91 (neg2 b4) b36 b62 (neg2 b27) (neg2 b21) b192 b476 b33 b8 b25 (neg2 b17) (neg2 b69)
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b373 : v 373 := u13x4 (d12995 v h) b414 b443 b544 (neg2 b4) b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u12x12 (d13257 v h) (neg2 b59) b443 b575 b509 (neg2 b208) b36 b476 b33 (neg2 b173) b576 b444 (neg2 b102)

theorem d14632 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 22 ∨ v 119 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 5 ∨ ¬ v 4 ∨ v 36 ∨ v 327 ∨ v 279 ∨ v 118 ∨ v 297 ∨ v 345 ∨ ¬ v 378 ∨ ¬ v 27 ∨ v 10 ∨ ¬ v 21 ∨ v 192 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 25 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b58 : ¬ v 58 := u8x1 (d13953 v h) b1 (neg2 b65) b328 b280 b279 b327 (neg2 b84)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b29 : ¬ v 29 := u4x2 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b30)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b34 : ¬ v 34 := u4x2 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b508 : v 508 := u9x2 (d13517 v h) b36 b34 (neg2 b378) b8 b476 b475 b507 b60
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d14633 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 544 ∨ ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b36 : ¬ v 36 := u10x0 (d14625 v h) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u13x0 (d14628 v h) b36 (neg2 b378) (neg2 b27) b10 (neg2 b21) b476 b33 b8 (neg2 b20) b25 b6 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b7 : v 7 := u17x0 (d14631 v h) b91 b544 (neg2 b4) b36 (neg2 b208) b62 (neg2 b27) (neg2 b21) b18 b476 b444 b33 b8 b25 (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b576 : ¬ v 576 := u25x0 (d14632 v h) (neg2 b22) b119 (neg2 b75) (neg2 b74) b5 (neg2 b4) b36 b327 b279 b118 b297 b345 (neg2 b378) (neg2 b27) b10 (neg2 b21) b192 b476 b33 b8 (neg2 b20) b25 b138 (neg2 b69)
  have b19 : v 19 := u9x6 (d13846 v h) b576 b444 b411 (neg2 b208) b476 b8 b18 (neg2 b69)
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b30 : ¬ v 30 := u4x3 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b305 : ¬ v 305 := u3x1 h.g24.c2187 (neg2 b413) b12
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b353 : ¬ v 353 := u5x1 (d10365 v h) b30 b477 b476 b475
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d14634 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 544 ∨ ¬ v 4 ∨ v 36 ∨ ¬ v 208 ∨ v 62 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  exact u17x17 (d14631 v h) b7 b91 b544 (neg2 b4) b36 (neg2 b208) b62 (neg2 b27) (neg2 b21) b18 b476 b444 b33 b8 b25 (neg2 b17) (neg2 b69)

theorem d14635 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 57 ∨ ¬ v 73 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 28 ∨ v 9 ∨ v 26 ∨ ¬ v 4 ∨ v 36 ∨ v 297 ∨ v 345 ∨ ¬ v 378 ∨ v 10 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 507 ∨ v 8 ∨ v 25 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b29 : ¬ v 29 := u10x6 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 b153 (neg2 b74) (neg2 b73)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b34 : ¬ v 34 := u4x2 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b39)
  have b508 : v 508 := u9x2 (d13517 v h) b36 b34 (neg2 b378) b8 b476 b475 b507 b60
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4) (neg2 b16)

theorem d14636 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b36 : ¬ v 36 := u10x0 (d14625 v h) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u13x0 (d14628 v h) b36 (neg2 b378) (neg2 b27) b10 (neg2 b21) b476 b33 b8 (neg2 b20) b25 b6 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u11x0 (d14633 v h) b544 (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b7 : v 7 := u16x0 (d14634 v h) b544 (neg2 b4) b36 (neg2 b208) b62 (neg2 b27) (neg2 b21) b18 b476 b444 b33 b8 b25 (neg2 b17) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b78 : v 78 := u22x0 (d14635 v h) (neg2 b57) (neg2 b73) (neg2 b75) (neg2 b74) b28 b9 b26 (neg2 b4) b36 b297 b345 (neg2 b378) b10 (neg2 b21) b18 b476 b507 b8 b25 b92 (neg2 b69)
  have b294 : ¬ v 294 := u3x0 h.g16.c1436 (neg2 b74) b28
  have b342 : ¬ v 342 := u3x0 h.g20.c1808 (neg2 b74) b28
  exact u11x11 (d14515 v h) (neg2 b78) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)

theorem d14637 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b36 : ¬ v 36 := u10x0 (d14625 v h) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b4 : v 4 := u13x0 (d14628 v h) b36 (neg2 b378) (neg2 b27) b10 (neg2 b21) b476 b33 b8 (neg2 b20) b25 b6 (neg2 b69)
  have b544 : v 544 := u10x0 (d14636 v h) (neg2 b208) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b323 : ¬ v 323 := u6x0 (d13844 v h) b508 b36 b25 b476 b33
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b275 : ¬ v 275 := u6x0 (d14626 v h) b508 b36 b476 b33 b25
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b5 : v 5 := u10x0 (d14627 v h) b374 b375 (neg2 b34) (neg2 b377) (neg2 b64) b124 b33 (neg2 b2) (neg2 b173)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b9 : v 9 := u22x6 (d14635 v h) b78 (neg2 b57) (neg2 b73) (neg2 b75) (neg2 b74) b28 b26 (neg2 b4) b36 b297 b345 (neg2 b378) b10 (neg2 b21) b18 b476 b507 b8 b25 b92 (neg2 b69)
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d14638 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u9x0 (d14637 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b123 : v 123 := u13x3 (d14616 v h) (neg2 b544) b149 (neg2 b102) (neg2 b36) (neg2 b378) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d14639 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 337 ∨ v 289 ∨ v 5 ∨ v 1 ∨ v 19 ∨ v 119 ∨ ¬ v 102 ∨ ¬ v 378 ∨ ¬ v 27 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 25 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b576 : v 576 := u7x0 (d13987 v h) b444 (neg2 b378) b7 b19 b18 (neg2 b69)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14640 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 1 ∨ v 159 ∨ v 149 ∨ v 19 ∨ v 119 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 36 ∨ ¬ v 378 ∨ ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b78 : v 78 := u16x0 (d14619 v h) b1 b149 b159 b124 b123 (neg2 b36) (neg2 b378) (neg2 b21) b18 b476 b33 (neg2 b20) b475 b92 (neg2 b69)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b7 : v 7 := u16x0 (d14639 v h) b337 b289 b5 b1 b19 b119 (neg2 b102) (neg2 b378) (neg2 b27) b18 b476 b444 b33 b25 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  have b288 : ¬ v 288 := u3x0 h.g16.c1390 (neg2 b73) b19
  have b336 : ¬ v 336 := u3x0 h.g20.c1762 (neg2 b73) b19
  exact u12x12 (d14086 v h) b35 (neg2 b102) b444 b443 b339 b291 b337 b289 b336 b288 b5 (neg2 b84)

theorem d14641 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 78 ∨ ¬ v 5 ∨ ¬ v 4 ∨ v 19 ∨ v 28 ∨ ¬ v 101 ∨ v 62 ∨ ¬ v 27 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b576 : v 576 := u7x0 (d13987 v h) b444 (neg2 b378) b7 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b608 : ¬ v 608 := u3x0 h.g38.c3402 (neg2 b65) b31
  have b281 : v 281 := u7x1 (d5349 v h) b60 (neg2 b78) b14 (neg2 b13) b6 (neg2 b5)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  exact u3x3 h.g38.c3415 (neg2 b610) (neg2 b341) b28

theorem d14642 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14610 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b208 : ¬ v 208 := u9x0 (d14637 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b4 : v 4 := u9x0 (d14638 v h) (neg2 b27) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b5 : v 5 := u20x0 (d14640 v h) b1 b159 b149 b19 b119 (neg2 b102) b508 (neg2 b36) (neg2 b378) (neg2 b27) (neg2 b21) b18 b476 b444 b33 (neg2 b20) b25 b6 (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b78 : v 78 := u10x1 (d13384 v h) b99 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b288 : ¬ v 288 := u3x0 h.g16.c1390 (neg2 b73) b19
  have b336 : ¬ v 336 := u3x0 h.g20.c1762 (neg2 b73) b19
  have b7 : v 7 := u15x0 (d14641 v h) (neg2 b78) (neg2 b5) (neg2 b4) b19 b28 (neg2 b101) b62 (neg2 b27) b18 b476 b444 b25 b6 (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d14643 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 74 ∨ v 194 ∨ v 124 ∨ v 340 ∨ v 292 ∨ v 189 ∨ v 99 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 27 ∨ ¬ v 21 ∨ v 192 ∨ v 187 ∨ v 443 ∨ v 18 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 85 ∨ v 158 ∨ v 153 ∨ v 6 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u9x9 (d13110 v h) b39 (neg2 b19) b33 (neg2 b22) b378 b192 b194 b124 (neg2 b75)

theorem d14644 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b27 : ¬ v 27 := u8x0 (d14642 v h) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b294 : ¬ v 294 := u3x0 h.g16.c1436 (neg2 b74) b28
  have b342 : ¬ v 342 := u3x0 h.g20.c1808 (neg2 b74) b28
  have b378 : v 378 := u24x0 (d14643 v h) (neg2 b74) b194 b124 b340 b292 b189 b99 (neg2 b29) (neg2 b36) b27 (neg2 b21) b192 b187 b443 b18 b444 b33 (neg2 b20) (neg2 b85) b158 b153 b6 (neg2 b93)
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b123 : v 123 := u13x3 (d14616 v h) (neg2 b544) b149 (neg2 b102) (neg2 b36) (neg2 b378) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b34 : v 34 := u9x5 (d14021 v h) (neg2 b544) b158 (neg2 b20) b159 b149 (neg2 b36) b18 b148
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  exact u2x2 h.g12.c1069 (neg2 b214) b15

theorem d14645 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 194 ∨ v 124 ∨ v 340 ∨ v 292 ∨ v 189 ∨ v 99 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 27 ∨ ¬ v 21 ∨ v 192 ∨ v 187 ∨ v 443 ∨ v 18 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 85 ∨ v 158 ∨ v 153 ∨ v 6 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b74 : ¬ v 74 := u24x1 (d14643 v h) b378 b194 b124 b340 b292 b189 b99 (neg2 b29) (neg2 b36) b27 (neg2 b21) b192 b187 b443 b18 b444 b33 (neg2 b20) (neg2 b85) b158 b153 b6 (neg2 b93)
  exact u2x2 h.g11.c1007 b74 (neg2 b62)

theorem d14646 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 378 ∨ v 1 ∨ v 159 ∨ v 149 ∨ v 340 ∨ v 292 ∨ ¬ v 36 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b7 : v 7 := u7x0 (d14605 v h) (neg2 b378) b1 (neg2 b62) b476 b475 (neg2 b84)
  have b78 : v 78 := u12x7 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) (neg2 b7) (neg2 b2) b18 b148
  have b19 : ¬ v 19 := u9x1 (d14587 v h) (neg2 b21) (neg2 b78) b18 b444 (neg2 b3) b6 (neg2 b17) b60
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d14647 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 91 ∨ ¬ v 72 ∨ ¬ v 378 ∨ v 1 ∨ ¬ v 4 ∨ v 28 ∨ v 346 ∨ v 298 ∨ v 218 ∨ v 213 ∨ v 476 ∨ v 8 ∨ v 475 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  exact u4x4 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4) (neg2 b16)

theorem d14648 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 378 ∨ ¬ v 4 ∨ v 124 ∨ v 159 ∨ v 149 ∨ v 28 ∨ v 346 ∨ v 298 ∨ ¬ v 36 ∨ v 218 ∨ v 213 ∨ ¬ v 21 ∨ v 18 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b123 : v 123 := u16x5 (d14619 v h) b78 b1 b149 b159 b124 (neg2 b36) (neg2 b378) (neg2 b21) b18 b476 b33 (neg2 b20) b475 b92 (neg2 b69)
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b7 : v 7 := u17x0 (d14647 v h) (neg2 b91) (neg2 b72) (neg2 b378) b1 (neg2 b4) b28 b346 b298 b218 b213 b476 b8 b475 (neg2 b85) (neg2 b2) (neg2 b84)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  exact u12x12 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148

theorem d14649 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 19 ∨ v 62 ∨ v 411 ∨ ¬ v 378 ∨ v 1 ∨ v 27 ∨ v 187 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 475 ∨ ¬ v 2 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b576 : v 576 := u7x0 (d13987 v h) b444 (neg2 b378) b7 b19 b18 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  exact u13x13 (d14003 v h) b27 (neg2 b13) (neg2 b74) b79 b444 b189 b411 b475 b187 (neg2 b2) b18 b476 b60

theorem d14650 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b27 : ¬ v 27 := u8x0 (d14642 v h) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b4 : v 4 := u8x0 (d14644 v h) (neg2 b21) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b378 : v 378 := u23x0 (d14645 v h) b194 b124 b340 b292 b189 b99 (neg2 b29) (neg2 b36) b27 (neg2 b21) b192 b187 b443 b18 b444 b33 (neg2 b20) (neg2 b85) b158 b153 b6 (neg2 b93)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b62 : ¬ v 62 := u16x0 (d14646 v h) (neg2 b378) b1 b159 b149 b340 b292 (neg2 b36) (neg2 b21) b18 b476 b444 (neg2 b20) b475 (neg2 b17) (neg2 b69)
  have b78 : v 78 := u21x0 (d14648 v h) (neg2 b378) (neg2 b4) b124 b159 b149 b28 b346 b298 (neg2 b36) b218 b213 (neg2 b21) b18 b476 b33 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b19 : ¬ v 19 := u9x1 (d14587 v h) (neg2 b21) (neg2 b78) b18 b444 (neg2 b3) b6 (neg2 b17) b60
  have b7 : v 7 := u14x0 (d14649 v h) b19 b62 b411 (neg2 b378) b1 b27 b187 b18 b476 b444 b475 (neg2 b2) (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d14651 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 378 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 159 ∨ v 18 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b123 : v 123 := u15x1 (d14607 v h) (neg2 b208) b58 b78 (neg2 b36) (neg2 b62) (neg2 b27) b18 b476 b33 b8 (neg2 b20) b475 (neg2 b85) (neg2 b69)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b7 : v 7 := u3x2 h.g12.c1044 (neg2 b208) (neg2 b91)
  exact u12x12 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148

theorem d14652 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b208 : ¬ v 208 := u13x0 (d14651 v h) b378 (neg2 b36) (neg2 b27) b159 b18 b476 b33 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b28 : ¬ v 28 := u4x2 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b30)
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  exact u11x11 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)

theorem d14653 (v : Nat → Prop) (h : Inputs v) : v 149 ∨ v 7 ∨ ¬ v 544 ∨ v 78 ∨ ¬ v 208 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : ¬ v 149 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b1 : v 1 := u14x2 (d14618 v h) b7 b78 b149 b124 b123 (neg2 b36) (neg2 b378) b18 b476 b33 (neg2 b20) b475 (neg2 b69)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b508 : ¬ v 508 := u3x0 h.g29.c2557 (neg2 b64) b38
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b81 : ¬ v 81 := u6x0 (d9797 v h) (neg2 b75) b124 b33 b123 b122
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c35 (neg2 b1) (neg2 b17) (neg2 b24)
  have b19 : ¬ v 19 := u10x2 (d7191 v h) (neg2 b36) (neg2 b24) b443 (neg2 b20) b508 (neg2 b102) b612 (neg2 b377) b444
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : ¬ v 13 := u17x1 (d13973 v h) (neg2 b36) b25 (neg2 b576) (neg2 b208) b475 (neg2 b20) (neg2 b378) b124 b7 b19 b18 b8 b476 b33 b91 (neg2 b69)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d14654 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 600 ∨ ¬ v 99 ∨ v 4 ∨ v 599 ∨ v 443 ∨ v 18 ∨ v 444 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b602 : ¬ v 602 := u3x0 h.g37.c3331 (neg2 b329) b4
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10252 v h) b6 (neg2 b287) b602 b600 (neg2 b99) b599

theorem d14655 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 544 ∨ v 4 ∨ ¬ v 378 ∨ v 18 ∨ v 444 ∨ ¬ v 20 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 17 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : v 149 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b599 : ¬ v 599 := u3x0 h.g37.c3308 (neg2 b378) b8
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b600 : ¬ v 600 := u2x0 h.g37.c3312 b66
  have b329 : ¬ v 329 := u9x0 (d14654 v h) b600 (neg2 b99) b4 b599 b443 b18 b444 b6
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b425 : v 425 := u5x4 (d9908 v h) b60 (neg2 b378) b8 b426
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b48 : v 48 := u2x1 h.g25.c2270 (neg2 b441)
  exact u4x4 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44) (neg2 b48)

theorem d14656 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 78 ∨ ¬ v 208 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b149 : ¬ v 149 := u11x0 (d14655 v h) (neg2 b544) b4 (neg2 b378) b18 b444 (neg2 b20) (neg2 b3) b6 (neg2 b17) b60
  have b7 : ¬ v 7 := u12x8 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b2) b18 b148
  exact u13x13 (d14653 v h) b149 b7 (neg2 b544) b78 (neg2 b208) (neg2 b378) (neg2 b36) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)

theorem d14657 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 4 ∨ v 78 ∨ v 297 ∨ ¬ v 208 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 243 ∨ v 18 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 25 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b62 : ¬ v 62 := u7x3 (d14605 v h) b7 (neg2 b378) b1 b476 b475 (neg2 b84)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b149 : v 149 := u14x3 (d14618 v h) b7 b78 b1 b124 b123 (neg2 b36) (neg2 b378) b18 b476 b33 (neg2 b20) b475 (neg2 b69)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b63 : ¬ v 63 := u8x1 (d13926 v h) b9 b1 (neg2 b378) b7 b475 b476 (neg2 b84)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b65 : ¬ v 65 := u7x1 (d13608 v h) b13 b7 b62 b1 b475 (neg2 b84)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b29 : v 29 := u9x8 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b28
  have b31 : v 31 := u8x4 (d7648 v h) b580 b7 (neg2 b84) b25 b13 (neg2 b94) b1
  exact u4x4 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29) (neg2 b31)

theorem d14658 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 149 ∨ ¬ v 7 ∨ v 78 ∨ ¬ v 36 ∨ v 159 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 2 ∨ v 158 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  exact u12x12 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) (neg2 b73) b78 (neg2 b7) (neg2 b2) b18 b148

theorem d14659 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 544 ∨ ¬ v 4 ∨ v 21 ∨ v 476 ∨ v 33 ∨ v 8 ∨ v 475 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b79 : v 79 := u2x1 h.g10.c865 b73
  have b63 : ¬ v 63 := u2x1 h.g10.c870 b73
  have b9 : v 9 := u5x1 (d14026 v h) b73 b1 b33 (neg2 b84)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  exact u11x11 (d14523 v h) b10 b576 b63 b21 b476 b544 b507 b8 b475 (neg2 b17) (neg2 b69)

theorem d14660 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 7 ∨ v 1 ∨ ¬ v 4 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 102 ∨ v 33 ∨ ¬ v 2 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b9 : v 9 := u5x1 (d14025 v h) b75 b1 b33 (neg2 b84)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d14661 (v : Nat → Prop) (h : Inputs v) : v 149 ∨ ¬ v 75 ∨ ¬ v 7 ∨ ¬ v 4 ∨ v 78 ∨ ¬ v 36 ∨ v 21 ∨ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b149 : ¬ v 149 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b544 : ¬ v 544 := u9x0 (d14021 v h) b158 (neg2 b20) b159 b149 b34 (neg2 b36) b18 b148
  have b73 : ¬ v 73 := u12x6 (d14035 v h) (neg2 b36) b159 b149 b158 (neg2 b20) (neg2 b75) b78 (neg2 b7) (neg2 b2) b18 b148
  exact u10x10 (d14659 v h) b73 b544 (neg2 b4) b21 b476 b33 b8 b475 (neg2 b17) (neg2 b69)

theorem d14662 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 249 ∨ v 9 ∨ v 40 ∨ ¬ v 7 ∨ ¬ v 208 ∨ ¬ v 378 ∨ ¬ v 36 ∨ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b576 : v 576 := u9x0 (d13846 v h) b444 b411 (neg2 b208) b476 b8 b19 b18 (neg2 b69)
  have b5 : v 5 := u14x11 (d13996 v h) (neg2 b36) b25 (neg2 b208) b21 (neg2 b378) (neg2 b7) b19 b18 b8 b476 b33 (neg2 b17) (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b95 : ¬ v 95 := u4x0 (d13871 v h) (neg2 b7) (neg2 b5) (neg2 b173)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  exact u2x2 h.g39.c3436 (neg2 b612) (neg2 b81)

theorem d14663 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 23 ∨ v 411 ∨ ¬ v 27 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 8 ∨ v 475 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d14664 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u9x0 (d14652 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b4 : v 4 := u11x0 (d14656 v h) b78 (neg2 b208) (neg2 b378) (neg2 b36) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b7 : v 7 := u16x0 (d14657 v h) (neg2 b4) b78 b297 (neg2 b208) (neg2 b378) (neg2 b36) b243 b18 b476 b33 b8 (neg2 b20) b25 b138 (neg2 b69)
  have b75 : v 75 := u10x0 (d14660 v h) (neg2 b7) b1 (neg2 b4) b411 (neg2 b36) (neg2 b102) b33 (neg2 b2) (neg2 b69)
  have b149 : v 149 := u14x0 (d14661 v h) (neg2 b75) (neg2 b7) (neg2 b4) b78 (neg2 b36) b21 b18 b476 b33 (neg2 b20) b475 (neg2 b17) (neg2 b69)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b346 : ¬ v 346 := u3x0 h.g21.c1835 (neg2 b99) b8
  have b298 : ¬ v 298 := u3x0 h.g16.c1463 (neg2 b99) b8
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b19 : v 19 := u17x0 (d14662 v h) b249 b9 b40 (neg2 b7) (neg2 b208) (neg2 b378) (neg2 b36) b21 b18 b476 b444 b33 b8 b25 (neg2 b17) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b576 : v 576 := u10x0 (d14663 v h) b23 b411 (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d14665 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 62 ∨ v 7 ∨ v 1 ∨ ¬ v 4 ∨ ¬ v 78 ∨ v 184 ∨ v 475 ∨ v 182 ∨ ¬ v 2 ∨ v 6 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b183 : v 183 := u6x3 (d9837 v h) (neg2 b78) (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d14666 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 73 ∨ ¬ v 78 ∨ ¬ v 208 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 124 ∨ v 194 ∨ v 184 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b295 : ¬ v 295 := u3x0 h.g16.c1442 (neg2 b78) b8
  have b343 : ¬ v 343 := u3x0 h.g20.c1814 (neg2 b78) b8
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b62 : ¬ v 62 := u7x3 (d14605 v h) b7 (neg2 b378) b1 b476 b475 (neg2 b84)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b79 : ¬ v 79 := u6x0 (d9813 v h) (neg2 b73) b149 b147 b148 b18
  have b65 : ¬ v 65 := u12x0 (d14665 v h) b62 b7 b1 (neg2 b4) (neg2 b78) b184 b475 b182 (neg2 b2) b6 (neg2 b84)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b19 : v 19 := u9x6 (d13846 v h) b576 b444 b411 (neg2 b208) b476 b8 b18 (neg2 b69)
  have b23 : v 23 := u10x1 (d14663 v h) b576 b411 (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d14668 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 75 ∨ ¬ v 7 ∨ ¬ v 78 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 27 ∨ ¬ v 102 ∨ v 18 ∨ v 476 ∨ v 444 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b23 : v 23 := u10x1 (d14663 v h) b576 b411 (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c49 (neg2 b7) (neg2 b20) (neg2 b23)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d14669 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u9x0 (d14652 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b78 : v 78 := u10x0 (d14664 v h) (neg2 b208) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b73 : v 73 := u10x0 (d14659 v h) b544 (neg2 b4) b21 b476 b33 b8 b475 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b7 : v 7 := u19x0 (d14666 v h) (neg2 b73) (neg2 b78) (neg2 b208) (neg2 b378) (neg2 b36) (neg2 b27) b124 b194 b184 b18 b476 b444 b33 b8 (neg2 b20) b475 b6 (neg2 b69)
  have b75 : v 75 := u10x0 (d14660 v h) (neg2 b7) b1 (neg2 b4) b411 (neg2 b36) (neg2 b102) b33 (neg2 b2) (neg2 b69)
  have b576 : v 576 := u15x0 (d14668 v h) (neg2 b75) (neg2 b7) (neg2 b78) b411 (neg2 b36) (neg2 b27) (neg2 b102) b18 b476 b444 (neg2 b20) b475 (neg2 b17) (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b183 : v 183 := u6x3 (d9837 v h) (neg2 b78) (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d14670 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 34 ∨ v 62 ∨ v 78 ∨ v 149 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 124 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 2 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b123 : v 123 := u14x5 (d14618 v h) b7 b78 b1 b149 b124 (neg2 b36) (neg2 b378) b18 b476 b33 (neg2 b20) b475 (neg2 b69)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b576 : v 576 := u10x0 (d14663 v h) b23 b411 (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : ¬ v 65 := u7x1 (d13608 v h) b13 b7 b62 b1 b475 (neg2 b84)
  exact u2x2 h.g35.c3056 (neg2 b576) b65

theorem d14671 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 612 ∨ v 122 ∨ v 7 ∨ ¬ v 377 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 508 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b19 : v 19 := u7x4 (d13987 v h) b576 b444 (neg2 b378) b7 b18 (neg2 b69)
  have b23 : v 23 := u10x1 (d14663 v h) b576 b411 (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b24 : ¬ v 24 := u10x1 (d7191 v h) (neg2 b36) (neg2 b19) b443 (neg2 b20) b508 (neg2 b102) b612 (neg2 b377) b444
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  exact u6x6 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b123 b122

theorem d14672 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 78 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u9x0 (d14669 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b378 : v 378 := u9x0 (d14652 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b62 : ¬ v 62 := u3x1 h.g31.c2723 (neg2 b544) b8
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b34 : v 34 := u9x5 (d14021 v h) (neg2 b544) b158 (neg2 b20) b159 b149 (neg2 b36) b18 b148
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b1 : v 1 := u18x0 (d14670 v h) (neg2 b34) b62 b78 b149 (neg2 b378) (neg2 b36) (neg2 b27) b124 b18 b476 b444 b33 b8 (neg2 b20) b475 (neg2 b2) (neg2 b69)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b576 : v 576 := u20x0 (d14671 v h) b612 b122 b7 (neg2 b377) (neg2 b75) (neg2 b73) b508 (neg2 b378) (neg2 b36) (neg2 b27) b21 b18 b476 b444 b33 b8 (neg2 b20) b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b9 : v 9 := u10x0 (d14088 v h) b373 (neg2 b102) b33 b612 (neg2 b379) b508 b475 b476 b25
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d14673 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 1 ∨ ¬ v 73 ∨ v 78 ∨ v 149 ∨ ¬ v 378 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 159 ∨ v 124 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u7x3 (d14605 v h) b7 (neg2 b378) b1 b476 b475 (neg2 b84)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b34 : ¬ v 34 := u18x1 (d14670 v h) b1 b62 b78 b149 (neg2 b378) (neg2 b36) (neg2 b27) b124 b18 b476 b444 b33 b8 (neg2 b20) b475 (neg2 b2) (neg2 b69)
  exact u11x11 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148

theorem d14674 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 36 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u9x0 (d14669 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b378 : v 378 := u9x0 (d14652 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : ¬ v 544 := u10x0 (d14672 v h) b78 (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b73 : v 73 := u10x0 (d14659 v h) b544 (neg2 b4) b21 b476 b33 b8 b475 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b7 : v 7 := u19x0 (d14673 v h) b1 (neg2 b73) b78 b149 (neg2 b378) (neg2 b36) (neg2 b27) b159 b124 b18 b476 b444 b33 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b75 : v 75 := u10x0 (d14660 v h) (neg2 b7) b1 (neg2 b4) b411 (neg2 b36) (neg2 b102) b33 (neg2 b2) (neg2 b69)
  exact u14x14 (d14661 v h) b149 (neg2 b75) (neg2 b7) (neg2 b4) b78 (neg2 b36) b21 b18 b476 b33 (neg2 b20) b475 (neg2 b17) (neg2 b69)

theorem d14675 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 78 ∨ ¬ v 378 ∨ ¬ v 27 ∨ v 184 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 8 ∨ v 475 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u7x3 (d14605 v h) b7 (neg2 b378) b1 b476 b475 (neg2 b84)
  have b65 : ¬ v 65 := u12x0 (d14665 v h) b62 b7 b1 (neg2 b4) (neg2 b78) b184 b475 b182 (neg2 b2) b6 (neg2 b84)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b23 : v 23 := u10x1 (d14663 v h) b576 b411 (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b373 : v 373 := u13x4 (d12995 v h) b414 b443 b544 (neg2 b4) b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  exact u6x6 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b182 b6

theorem d14676 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : v 378 := u9x0 (d14652 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b208 : ¬ v 208 := u9x0 (d14669 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b78 : v 78 := u9x0 (d14674 v h) (neg2 b36) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b7 : v 7 := u12x0 (d14675 v h) (neg2 b78) (neg2 b378) (neg2 b27) b184 b18 b476 b444 b8 b475 (neg2 b17) (neg2 b69)
  have b75 : v 75 := u10x0 (d14660 v h) (neg2 b7) b1 (neg2 b4) b411 (neg2 b36) (neg2 b102) b33 (neg2 b2) (neg2 b69)
  have b576 : v 576 := u15x0 (d14668 v h) (neg2 b75) (neg2 b7) (neg2 b78) b411 (neg2 b36) (neg2 b27) (neg2 b102) b18 b476 b444 (neg2 b20) b475 (neg2 b17) (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u8x1 (d12961 v h) b33 (neg2 b379) b508 b540 b373 b1 (neg2 b84)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d14677 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 297 ∨ v 345 ∨ v 298 ∨ v 346 ∨ v 476 ∨ v 8 ∨ v 475 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  exact u11x11 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)

theorem d14678 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 22 ∨ ¬ v 64 ∨ ¬ v 72 ∨ v 36 ∨ ¬ v 27 ∨ v 21 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 8 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b342 : ¬ v 342 := u3x0 h.g20.c1806 (neg2 b72) b8
  have b294 : ¬ v 294 := u3x0 h.g16.c1434 (neg2 b72) b8
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b19 : v 19 := u9x6 (d13846 v h) b576 b444 b411 (neg2 b208) b476 b8 b18 (neg2 b69)
  have b23 : v 23 := u10x1 (d14663 v h) b576 b411 (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b39 : ¬ v 39 := u4x3 h.g4.c362 (neg2 b22) (neg2 b23) (neg2 b38)
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  exact u6x6 (d9868 v h) b80 (neg2 b75) b36 b229 b227 b228

theorem d14679 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 7 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : ¬ v 36 := u8x0 (d14676 v h) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b78 : ¬ v 78 := u12x1 (d14675 v h) b7 (neg2 b378) (neg2 b27) b184 b18 b476 b444 b8 b475 (neg2 b17) (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b149 : ¬ v 149 := u11x0 (d14655 v h) (neg2 b544) b4 (neg2 b378) b18 b444 (neg2 b20) (neg2 b3) b6 (neg2 b17) b60
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b508 : ¬ v 508 := u15x0 (d14678 v h) (neg2 b22) (neg2 b64) (neg2 b72) b36 (neg2 b27) b21 b18 b476 b444 b8 (neg2 b20) b25 (neg2 b85) (neg2 b69)
  have b323 : ¬ v 323 := u6x0 (d13844 v h) b508 b36 b25 b476 b33
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b275 : ¬ v 275 := u6x0 (d14626 v h) b508 b36 b476 b33 b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b373 : ¬ v 373 := u8x0 (d13069 v h) (neg2 b34) (neg2 b64) b123 b33 (neg2 b2) b124 (neg2 b75)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u5x5 (d10305 v h) b7 (neg2 b378) b374 b375 b373

theorem d14681 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 1 ∨ ¬ v 4 ∨ ¬ v 72 ∨ v 7 ∨ v 62 ∨ v 184 ∨ v 475 ∨ v 182 ∨ ¬ v 2 ∨ v 6 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d14682 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 411 ∨ ¬ v 208 ∨ ¬ v 27 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 8 ∨ v 475 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u9x6 (d13846 v h) b576 b444 b411 (neg2 b208) b476 b8 b18 (neg2 b69)
  have b414 : ¬ v 414 := u11x0 (d13333 v h) b475 b443 b575 (neg2 b27) b476 b8 (neg2 b93) b576 b444 b18
  have b23 : v 23 := u10x1 (d14663 v h) b576 b411 (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  exact u5x5 (d10364 v h) (neg2 b359) b31 b477 b476 b475

theorem d14683 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : ¬ v 36 := u8x0 (d14676 v h) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : v 4 := u9x0 (d14679 v h) b7 (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  exact u12x12 (d14681 v h) (neg2 b576) b1 (neg2 b4) (neg2 b72) b7 b62 b184 b475 b182 (neg2 b2) b6 (neg2 b84)

theorem d14684 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 7 ∨ v 374 ∨ v 375 ∨ ¬ v 34 ∨ ¬ v 576 ∨ ¬ v 102 ∨ v 443 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 6 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b22 : v 22 := u3x2 h.g35.c3063 (neg2 b576) (neg2 b64)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b5 : v 5 := u10x0 (d14627 v h) b374 b375 (neg2 b34) (neg2 b377) (neg2 b64) b124 b33 (neg2 b2) (neg2 b173)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b83 : ¬ v 83 := u4x0 (d10301 v h) b374 b375 b373
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d14685 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : ¬ v 36 := u8x0 (d14676 v h) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b323 : ¬ v 323 := u6x0 (d13844 v h) b508 b36 b25 b476 b33
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b275 : ¬ v 275 := u6x0 (d14626 v h) b508 b36 b476 b33 b25
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b7 : v 7 := u8x0 (d14683 v h) (neg2 b27) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b544 : ¬ v 544 := u15x0 (d14684 v h) (neg2 b7) b374 b375 (neg2 b34) (neg2 b576) (neg2 b102) b443 b444 b33 (neg2 b20) (neg2 b85) (neg2 b2) b6 (neg2 b173)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b34)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b80 : ¬ v 80 := u4x0 (d10295 v h) b374 b375 b373
  exact u6x6 (d9868 v h) b80 (neg2 b75) b36 b229 b227 b228

theorem d14686 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 149 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 218 ∨ v 21 ∨ v 18 ∨ v 476 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b7 : ¬ v 7 := u11x2 (d14658 v h) (neg2 b62) b149 b78 (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b253 : v 253 := u13x3 (d13705 v h) b88 b218 (neg2 b3) b8 b21 b80 (neg2 b73) (neg2 b72) b81 (neg2 b29) (neg2 b17) (neg2 b69)
  have b123 : v 123 := u21x18 (d13991 v h) b21 (neg2 b20) b343 b342 b295 b294 (neg2 b75) (neg2 b73) (neg2 b72) b81 b58 b78 b80 b7 b18 b8 b476 b33 (neg2 b17) (neg2 b69)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u2x2 h.g8.c693 (neg2 b123) (neg2 b95)

theorem d14687 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 612 ∨ v 122 ∨ ¬ v 377 ∨ v 342 ∨ v 294 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 57 ∨ ¬ v 34 ∨ ¬ v 74 ∨ v 7 ∨ v 27 ∨ v 21 ∨ v 187 ∨ v 443 ∨ v 476 ∨ v 444 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b24 : ¬ v 24 := u10x1 (d7191 v h) (neg2 b36) (neg2 b19) b443 (neg2 b20) b508 (neg2 b102) b612 (neg2 b377) b444
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b79 : ¬ v 79 := u6x0 (d9889 v h) (neg2 b73) b259 b21 b257 b258
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b123 : v 123 := u6x4 (d9797 v h) (neg2 b81) (neg2 b75) b124 b33 b122
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b80 : v 80 := u6x0 (d9856 v h) (neg2 b57) b7 b213 b212 b214
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b39 : v 39 := u2x1 h.g8.c694 (neg2 b123)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b345 : ¬ v 345 := u3x0 h.g20.c1827 (neg2 b91) b7
  have b297 : ¬ v 297 := u3x0 h.g16.c1455 (neg2 b91) b7
  have b28 : ¬ v 28 := u4x0 h.g5.c441 (neg2 b31) (neg2 b36) (neg2 b39)
  exact u12x12 (d13877 v h) (neg2 b80) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)

theorem d14688 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 411 ∨ v 27 ∨ v 18 ∨ v 476 ∨ v 444 ∨ v 475 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b329 : ¬ v 329 := u8x0 (d5726 v h) b443 b444 b18 b475 b476 b26 b27
  have b281 : ¬ v 281 := u8x0 (d5781 v h) b443 b444 b475 b476 b18 b26 b27
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14689 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 7 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : ¬ v 27 := u7x0 (d14685 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b378 : v 378 := u12x0 (d14686 v h) b149 (neg2 b29) (neg2 b36) b218 b21 b18 b476 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b62 : ¬ v 62 := u3x1 h.g31.c2723 (neg2 b544) b8
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b34 : v 34 := u9x5 (d14021 v h) (neg2 b544) b158 (neg2 b20) b159 b149 (neg2 b36) b18 b148
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b19 : ¬ v 19 := u24x0 (d14687 v h) b612 b122 (neg2 b377) b342 b294 (neg2 b75) (neg2 b73) (neg2 b57) (neg2 b34) (neg2 b74) b7 b27 b21 b187 b443 b476 b444 b33 b8 (neg2 b20) b475 b138 (neg2 b69)
  have b1 : v 1 := u14x5 (d14649 v h) b7 b19 b62 b411 (neg2 b378) b27 b187 b18 b476 b444 b475 (neg2 b2) (neg2 b69)
  have b576 : v 576 := u7x0 (d13987 v h) b444 (neg2 b378) b7 b19 b18 (neg2 b69)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u10x10 (d14088 v h) b9 b373 (neg2 b102) b33 b612 (neg2 b379) b508 b475 b476 b25

theorem d14690 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 73 ∨ ¬ v 4 ∨ v 7 ∨ ¬ v 26 ∨ ¬ v 378 ∨ v 149 ∨ v 346 ∨ v 298 ∨ ¬ v 36 ∨ v 218 ∨ v 213 ∨ v 159 ∨ v 124 ∨ v 18 ∨ v 476 ∨ v 33 ∨ v 8 ∨ ¬ v 20 ∨ v 475 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b123 : v 123 := u14x5 (d14618 v h) b7 b78 b1 b149 b124 (neg2 b36) (neg2 b378) b18 b476 b33 (neg2 b20) b475 (neg2 b69)
  have b34 : v 34 := u11x5 (d14007 v h) b78 b159 b149 (neg2 b75) (neg2 b73) (neg2 b36) b158 (neg2 b20) b18 b148
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b28 : ¬ v 28 := u4x1 h.g5.c429 (neg2 b26) (neg2 b34) (neg2 b36)
  exact u17x17 (d14647 v h) b7 (neg2 b91) (neg2 b72) (neg2 b378) b1 (neg2 b4) b28 b346 b298 b218 b213 b476 b8 b475 (neg2 b85) (neg2 b2) (neg2 b84)

theorem d14691 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : ¬ v 27 := u7x0 (d14685 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b378 : v 378 := u12x0 (d14686 v h) b149 (neg2 b29) (neg2 b36) b218 b21 b18 b476 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b4 : v 4 := u8x0 (d14689 v h) b7 b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b26) (neg2 b29)
  have b62 : ¬ v 62 := u7x3 (d14605 v h) b7 (neg2 b378) b1 b476 b475 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b63 : ¬ v 63 := u8x1 (d13926 v h) b9 b1 (neg2 b378) b7 b475 b476 (neg2 b84)
  have b78 : v 78 := u22x0 (d14690 v h) (neg2 b73) (neg2 b4) b7 (neg2 b26) (neg2 b378) b149 b346 b298 (neg2 b36) b218 b213 b159 b124 b18 b476 b33 b8 (neg2 b20) b475 b92 (neg2 b69)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b65 : ¬ v 65 := u12x0 (d14665 v h) b62 b7 b1 (neg2 b4) (neg2 b78) b184 b475 b182 (neg2 b2) b6 (neg2 b84)
  have b576 : v 576 := u11x1 (d14523 v h) b10 b63 b21 b476 b544 b507 b8 b475 (neg2 b17) (neg2 b69)
  exact u2x2 h.g35.c3056 (neg2 b576) b65

theorem d14692 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b21 : ¬ v 21 := u7x0 (d14650 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b27 : ¬ v 27 := u7x0 (d14685 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b378 : v 378 := u12x0 (d14686 v h) b149 (neg2 b29) (neg2 b36) b218 b21 b18 b476 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b7 : v 7 := u7x0 (d14691 v h) b18 b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b75 : v 75 := u5x0 (d14025 v h) b9 b1 b33 (neg2 b84)
  have b73 : v 73 := u5x0 (d14026 v h) b9 b1 b33 (neg2 b84)
  have b78 : v 78 := u11x0 (d14007 v h) b159 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b4 : v 4 := u16x2 (d14243 v h) b34 b158 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b300 : ¬ v 300 := u3x0 h.g17.c1480 (neg2 b73) b21
  have b348 : ¬ v 348 := u3x0 h.g21.c1852 (neg2 b73) b21
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b26) (neg2 b29)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14693 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 21 ∨ v 378 ∨ ¬ v 18 ∨ v 507 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b24 : ¬ v 24 := u8x2 (d14326 v h) (neg2 b2) b81 (neg2 b21) (neg2 b57) b248 (neg2 b18) b247
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  exact u13x13 (d14213 v h) b138 (neg2 b102) b367 (neg2 b21) b319 b369 b321 (neg2 b18) (neg2 b20) (neg2 b62) b507 (neg2 b17) (neg2 b69)

theorem d14694 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 27 ∨ v 378 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b18 : v 18 := u6x0 (d14692 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b612 : ¬ v 612 := u11x3 (d11598 v h) (neg2 b62) b9 (neg2 b21) b7 (neg2 b20) b1 (neg2 b84) b507 b539 (neg2 b17)
  have b94 : v 94 := u13x6 (d14591 v h) b378 b612 b7 b90 b89 (neg2 b18) b366 b318 (neg2 b57) b80 (neg2 b2) (neg2 b69)
  have b95 : v 95 := u8x0 (d14693 v h) (neg2 b21) b378 (neg2 b18) b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b98 : ¬ v 98 := u11x0 (d13992 v h) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)
  have b99 : ¬ v 99 := u11x0 (d14032 v h) b297 b345 b343 b342 b295 b294 b475 (neg2 b85) b8 b476
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b91 : v 91 := u10x9 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33
  have b26 : v 26 := u9x2 (d14553 v h) b78 (neg2 b35) b34 b154 b159 (neg2 b27) (neg2 b62) b92
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d14695 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 249 ∨ ¬ v 13 ∨ v 254 ∨ ¬ v 14 ∨ v 378 ∨ v 252 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d14696 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 378 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b18 : v 18 := u6x0 (d14692 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u9x0 (d14694 v h) (neg2 b27) b378 (neg2 b36) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b95 : v 95 := u8x0 (d14695 v h) b249 (neg2 b13) b254 (neg2 b14) b378 b252 b247
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b119 : v 119 := u10x1 (d14242 v h) b58 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b98 : v 98 := u2x1 h.g8.c681 (neg2 b119)
  exact u11x11 (d13992 v h) (neg2 b98) b297 b345 b343 b342 b295 b294 b7 b475 b476 (neg2 b84)

theorem d14697 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u6x0 (d14692 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b27 : ¬ v 27 := u8x0 (d14696 v h) b378 (neg2 b36) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b612 : v 612 := u13x1 (d14591 v h) b378 b7 b90 b89 (neg2 b18) b94 b366 b318 (neg2 b57) b80 (neg2 b2) (neg2 b69)
  have b24 : ¬ v 24 := u8x2 (d14226 v h) (neg2 b2) b213 (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : ¬ v 21 := u11x0 (d14596 v h) (neg2 b18) (neg2 b36) b94 b59 b80 (neg2 b62) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d14698 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 378 ∨ v 34 ∨ v 7 ∨ ¬ v 18 ∨ v 476 ∨ v 33 ∨ v 475 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b63 : v 63 := u8x0 (d13819 v h) b9 b1 b33 b34 (neg2 b18) (neg2 b17) (neg2 b69)
  exact u8x8 (d13926 v h) b9 (neg2 b63) b1 (neg2 b378) b7 b475 b476 (neg2 b84)

theorem d14699 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 80 ∨ ¬ v 9 ∨ ¬ v 57 ∨ v 21 ∨ ¬ v 544 ∨ ¬ v 18 ∨ v 257 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d14700 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 508 ∨ v 80 ∨ ¬ v 9 ∨ ¬ v 102 ∨ ¬ v 57 ∨ ¬ v 544 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b10 : ¬ v 10 := u4x2 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b14)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d14701 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 9 ∨ v 576 ∨ ¬ v 57 ∨ v 21 ∨ ¬ v 544 ∨ v 411 ∨ ¬ v 36 ∨ ¬ v 18 ∨ v 444 ∨ v 33 ∨ ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b508 : ¬ v 508 := u11x0 (d14699 v h) b80 (neg2 b9) (neg2 b57) b21 (neg2 b544) (neg2 b18) b257 (neg2 b20) (neg2 b17) (neg2 b69)
  have b24 : ¬ v 24 := u14x0 (d14700 v h) b508 b80 (neg2 b9) (neg2 b102) (neg2 b57) (neg2 b544) b411 (neg2 b36) (neg2 b18) b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b79 : ¬ v 79 := u6x0 (d9889 v h) (neg2 b73) b259 b21 b257 b258
  have b575 : ¬ v 575 := u2x0 h.g34.c3046 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d14702 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 349 ∨ v 277 ∨ v 325 ∨ ¬ v 380 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 102 ∨ v 351 ∨ ¬ v 64 ∨ v 411 ∨ ¬ v 378 ∨ v 34 ∨ v 324 ∨ v 276 ∨ v 7 ∨ v 90 ∨ v 89 ∨ v 33 ∨ v 25 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b348 : ¬ v 348 := u2x0 h.g21.c1847 (neg2 b64)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b275 : ¬ v 275 := u6x5 (d10007 v h) b89 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b11 : v 11 := u5x2 (d9723 v h) (neg2 b64) (neg2 b380) b401 b402
  have b59 : v 59 := u5x0 (d9718 v h) (neg2 b378) b393 b394 b7
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d14703 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b18 : v 18 := u6x0 (d14692 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b324 : ¬ v 324 := u3x0 h.g19.c1673 (neg2 b74) b25
  have b276 : ¬ v 276 := u3x0 h.g15.c1301 (neg2 b74) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14544 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b378 : v 378 := u7x0 (d14697 v h) (neg2 b36) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b21 : ¬ v 21 := u10x1 (d13902 v h) (neg2 b2) b34 (neg2 b378) b7 (neg2 b18) b476 b33 (neg2 b17) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b300 : ¬ v 300 := u2x0 h.g17.c1475 (neg2 b64)
  have b348 : ¬ v 348 := u2x0 h.g21.c1847 (neg2 b64)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b576 : ¬ v 576 := u3x0 h.g35.c3063 (neg2 b64) b22
  have b9 : v 9 := u10x0 (d14698 v h) (neg2 b378) b34 b7 (neg2 b18) b476 b33 b475 (neg2 b17) (neg2 b69)
  have b80 : v 80 := u14x0 (d14701 v h) (neg2 b9) b576 (neg2 b57) b21 (neg2 b544) b411 (neg2 b36) (neg2 b18) b444 b33 (neg2 b20) (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u2x0 h.g26.c2288 (neg2 b80)
  have b380 : v 380 := u2x0 h.g30.c2657 (neg2 b80)
  have b325 : ¬ v 325 := u3x0 h.g19.c1681 (neg2 b80) b25
  have b277 : ¬ v 277 := u3x0 h.g15.c1309 (neg2 b80) b25
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b94 : ¬ v 94 := u22x0 (d14702 v h) b349 b277 b325 (neg2 b380) (neg2 b9) (neg2 b38) (neg2 b102) b351 (neg2 b64) b411 (neg2 b378) b34 b324 b276 b7 b90 b89 b33 b25 (neg2 b137) (neg2 b69)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b347 : ¬ v 347 := u6x2 (d10091 v h) b90 b352 b349 b351 b348
  have b299 : ¬ v 299 := u6x1 (d10035 v h) b89 b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14704 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b476 : ¬ v 476 := u6x0 (d14597 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b18 : v 18 := u6x0 (d14692 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b276 : ¬ v 276 := u3x0 h.g15.c1301 (neg2 b74) b25
  have b324 : ¬ v 324 := u3x0 h.g19.c1673 (neg2 b74) b25
  have b36 : ¬ v 36 := u6x0 (d14703 v h) b33 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b508 : v 508 := u14x0 (d13831 v h) b36 (neg2 b64) b476 (neg2 b378) b123 b475 b7 b124 b33 b8 b1 (neg2 b2) (neg2 b69)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b9 : v 9 := u8x0 (d13926 v h) (neg2 b63) b1 (neg2 b378) b7 b475 b476 (neg2 b84)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b80 : v 80 := u11x1 (d14699 v h) (neg2 b508) (neg2 b9) (neg2 b57) b21 (neg2 b544) (neg2 b18) b257 (neg2 b20) (neg2 b17) (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b382 : v 382 := u2x0 h.g37.c3251 (neg2 b80)
  have b325 : ¬ v 325 := u3x0 h.g19.c1681 (neg2 b80) b25
  have b277 : ¬ v 277 := u3x0 h.g15.c1309 (neg2 b80) b25
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b275 : ¬ v 275 := u6x5 (d10007 v h) b89 b280 b277 b276 b279
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u5x5 (d10308 v h) b15 (neg2 b382) b374 b375 b373

theorem d14705 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 18 ∨ v 36 ∨ ¬ v 75 ∨ ¬ v 33 ∨ v 8 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b476 : v 476 := u11x5 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b342 b294 b8 b475 (neg2 b85)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b99 : ¬ v 99 := u2x1 h.g11.c944 (neg2 b184)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  exact u12x12 (d14447 v h) b78 b58 b99 b243 (neg2 b29) (neg2 b21) b118 b18 (neg2 b61) b25 b92 (neg2 b69)

theorem d14706 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 18 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u5x0 (d14704 v h) (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b378 : v 378 := u9x0 (d14705 v h) b18 b36 (neg2 b75) (neg2 b33) b8 b25 b6 (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b30 : ¬ v 30 := u19x1 (d14295 v h) (neg2 b21) b507 b10 b149 (neg2 b29) b411 (neg2 b101) b373 b508 b612 b8 b18 (neg2 b62) (neg2 b102) (neg2 b3) (neg2 b33) (neg2 b17) (neg2 b69)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b58 : v 58 := u6x0 (d9793 v h) (neg2 b74) b119 b117 b25 b118
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b1 : v 1 := u8x0 (d14220 v h) (neg2 b58) b328 b280 b279 b327 (neg2 b62) (neg2 b84)
  have b4 : v 4 := u10x0 (d14451 v h) b508 (neg2 b379) b10 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  exact u4x4 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3) (neg2 b4)

theorem d14707 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 10 ∨ v 476 ∨ v 18 ∨ v 36 ∨ ¬ v 75 ∨ ¬ v 33 ∨ v 8 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b378 : v 378 := u9x0 (d14705 v h) b18 b36 (neg2 b75) (neg2 b33) b8 b25 b6 (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b34 : v 34 := u9x1 (d13517 v h) b36 b508 (neg2 b378) b8 b476 b475 b507 b60
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b361 : ¬ v 361 := u2x0 h.g22.c1948 (neg2 b65)
  have b313 : ¬ v 313 := u2x0 h.g18.c1576 (neg2 b65)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b80 : v 80 := u6x0 (d9868 v h) (neg2 b75) b36 b229 b227 b228
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b580 : ¬ v 580 := u2x0 h.g35.c3098 (neg2 b80)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d14708 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 18 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b33 : v 33 := u5x0 (d14704 v h) (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b476 : ¬ v 476 := u6x0 (d14706 v h) b18 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b378 : v 378 := u9x0 (d14705 v h) b18 b36 (neg2 b75) (neg2 b33) b8 b25 b6 (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b544 : ¬ v 544 := u11x0 (d14707 v h) b10 b476 b18 b36 (neg2 b75) (neg2 b33) b8 b25 b6 (neg2 b69)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b508 : v 508 := u9x2 (d13517 v h) b36 b34 (neg2 b378) b8 b476 b475 b507 b60
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d14709 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 18 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : ¬ v 476 := u6x0 (d14706 v h) b18 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b33 : v 33 := u5x0 (d14704 v h) (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b378 : v 378 := u9x0 (d14705 v h) b18 b36 (neg2 b75) (neg2 b33) b8 b25 b6 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b312 : ¬ v 312 := u2x0 h.g18.c1566 (neg2 b64)
  have b360 : ¬ v 360 := u2x0 h.g22.c1938 (neg2 b64)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b576 : v 576 := u10x0 (d14682 v h) b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b34 : v 34 := u7x2 (d14300 v h) (neg2 b544) (neg2 b576) b159 (neg2 b3) (neg2 b33) (neg2 b17)
  have b361 : ¬ v 361 := u2x0 h.g22.c1948 (neg2 b65)
  have b313 : ¬ v 313 := u2x0 h.g18.c1576 (neg2 b65)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b80 : v 80 := u6x0 (d9868 v h) (neg2 b75) b36 b229 b227 b228
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b580 : ¬ v 580 := u2x0 h.g35.c3098 (neg2 b80)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d14710 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b33 : v 33 := u5x0 (d14704 v h) (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b378 : v 378 := u9x0 (d14705 v h) b18 b36 (neg2 b75) (neg2 b33) b8 b25 b6 (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b476 : ¬ v 476 := u6x0 (d14706 v h) b18 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b10 : v 10 := u6x0 (d14708 v h) b18 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b544 : ¬ v 544 := u6x0 (d14709 v h) b18 (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x5 (d13505 v h) b544 b8 (neg2 b378) b476 b475 (neg2 b85) b60
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b508 : v 508 := u9x2 (d13517 v h) b36 b34 (neg2 b378) b8 b476 b475 b507 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  exact u10x10 (d14682 v h) b576 b411 (neg2 b208) (neg2 b27) b18 b476 b444 b8 b475 (neg2 b69)

theorem d14711 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 20 ∨ v 227 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b21 : ¬ v 21 := u8x1 (d14693 v h) b95 b378 (neg2 b18) b507 (neg2 b20) (neg2 b17) (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d14712 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 378 ∨ v 4 ∨ v 34 ∨ v 507 ∨ ¬ v 102 ∨ v 36 ∨ ¬ v 75 ∨ ¬ v 33 ∨ v 8 ∨ v 227 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u3x3 h.g29.c2567 (neg2 b509) (neg2 b317) b40

theorem d14713 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b33 : v 33 := u5x0 (d14704 v h) (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b342 : ¬ v 342 := u3x0 h.g20.c1809 (neg2 b75) b36
  have b294 : ¬ v 294 := u3x0 h.g16.c1437 (neg2 b75) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b345 : ¬ v 345 := u3x0 (d12534 v h) (neg2 b173) (neg2 b208)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b297 : ¬ v 297 := u4x0 (d12486 v h) (neg2 b27) (neg2 b173) (neg2 b208)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b18 : v 18 := u5x0 (d14710 v h) (neg2 b20) b25 (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b378 : v 378 := u7x0 (d14711 v h) (neg2 b18) (neg2 b33) (neg2 b20) b227 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u14x0 (d14712 v h) (neg2 b378) b4 b34 b507 (neg2 b102) b36 (neg2 b75) (neg2 b33) b8 b227 (neg2 b3) (neg2 b85) b60
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b508 : v 508 := u9x2 (d13517 v h) b36 b34 (neg2 b378) b8 b476 b475 b507 b60
  have b544 : v 544 := u8x0 (d13505 v h) b8 (neg2 b378) b476 b475 b4 (neg2 b85) b60
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b10 : v 10 := u3x2 h.g31.c2724 (neg2 b544) (neg2 b63)
  have b9 : v 9 := u8x0 (d13926 v h) (neg2 b63) b1 (neg2 b378) b7 b475 b476 (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b80 : v 80 := u11x1 (d14699 v h) (neg2 b508) (neg2 b9) (neg2 b57) b21 (neg2 b544) (neg2 b18) b257 (neg2 b20) (neg2 b17) (neg2 b69)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b28 : v 28 := u12x1 (d13877 v h) (neg2 b80) b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b26 : ¬ v 26 := u4x2 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b28)
  have b32 : ¬ v 32 := u4x3 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b28)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b293 : v 293 := u7x0 (d13481 v h) b25 b26 b62 (neg2 b17) (neg2 b18) (neg2 b376)
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b614 : v 614 := u5x2 (d10276 v h) b36 (neg2 b293) b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d14714 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 476 ∨ ¬ v 24 ∨ v 58 ∨ v 78 ∨ v 80 ∨ ¬ v 62 ∨ v 18 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b19 : ¬ v 19 := u4x0 h.g3.c324 (neg2 b22) (neg2 b27) (neg2 b30)
  have b32 : ¬ v 32 := u4x3 h.g4.c335 (neg2 b22) (neg2 b24) (neg2 b30)
  have b411 : v 411 := u8x2 (d14547 v h) b18 b576 b19 (neg2 b62) b444 b8 (neg2 b69)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : ¬ v 382 := u4x1 (d12819 v h) (neg2 b411) (neg2 b24) (neg2 b17)
  exact u2x2 h.g37.c3247 b382 b66

theorem d14716 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 35 ∨ v 378 ∨ v 33 ∨ v 124 ∨ v 154 ∨ v 119 ∨ v 25 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b91 : v 91 := u10x9 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d14717 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 14 ∨ v 444 ∨ v 378 ∨ v 18 ∨ v 33 ∨ ¬ v 29 ∨ ¬ v 101 ∨ v 243 ∨ v 194 ∨ v 189 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b27 : ¬ v 27 := u12x0 (d14716 v h) (neg2 b38) (neg2 b35) b378 b33 b124 b154 b119 b25 (neg2 b2) b153 (neg2 b173)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b22 : ¬ v 22 := u9x3 (d13110 v h) b39 (neg2 b19) b33 b378 b192 b194 b124 (neg2 b75)
  have b10 : ¬ v 10 := u4x0 h.g2.c220 (neg2 b14) (neg2 b29) (neg2 b31)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  exact u2x2 h.g9.c805 (neg2 b149) b99

theorem d14718 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b80 : ¬ v 80 := u2x1 h.g27.c2405 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b24 : v 24 := u8x0 (d14144 v h) b81 b20 (neg2 b73) b80 b257 (neg2 b17) (neg2 b69)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : v 39 := u14x0 (d14717 v h) (neg2 b14) b444 b378 b18 b33 (neg2 b29) (neg2 b101) b243 b194 b189 b25 b6 (neg2 b69)
  have b8 : ¬ v 8 := u4x0 h.g3.c245 (neg2 b14) (neg2 b36) (neg2 b39)
  have b476 : v 476 := u11x5 (d14533 v h) (neg2 b62) b297 b345 b298 b346 b342 b294 b8 b475 (neg2 b85)
  exact u11x11 (d14714 v h) b8 (neg2 b476) (neg2 b24) b58 b78 b80 (neg2 b62) b18 b25 (neg2 b17) (neg2 b69)

theorem d14719 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b19 : v 19 := u8x3 (d14547 v h) b18 b576 b411 (neg2 b62) b444 b8 (neg2 b69)
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b78 : v 78 := u11x4 (d14714 v h) b8 (neg2 b476) (neg2 b24) b58 b80 (neg2 b62) b18 b25 (neg2 b17) (neg2 b69)
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d14720 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 24 ∨ v 444 ∨ v 576 ∨ ¬ v 476 ∨ v 18 ∨ ¬ v 29 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14722 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 600 ∨ ¬ v 382 ∨ ¬ v 377 ∨ ¬ v 30 ∨ v 78 ∨ v 4 ∨ ¬ v 27 ∨ v 16 ∨ ¬ v 24 ∨ v 444 ∨ ¬ v 73 ∨ v 18 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b22 : ¬ v 22 := u4x1 h.g3.c324 (neg2 b19) (neg2 b27) (neg2 b30)
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b99 : ¬ v 99 := u9x2 (d14654 v h) (neg2 b329) b600 b4 b599 b443 b18 b444 b6
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  exact u2x2 h.g9.c805 (neg2 b149) b99

theorem d14723 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ v 4 ∨ ¬ v 27 ∨ v 16 ∨ ¬ v 24 ∨ v 444 ∨ v 576 ∨ ¬ v 476 ∨ v 18 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b600 : ¬ v 600 := u2x0 h.g37.c3312 b66
  have b19 : ¬ v 19 := u15x0 (d14722 v h) b600 (neg2 b382) (neg2 b377) (neg2 b30) b78 b4 (neg2 b27) b16 (neg2 b24) b444 (neg2 b73) b18 b6 (neg2 b69)
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14724 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 21 ∨ ¬ v 27 ∨ ¬ v 24 ∨ v 373 ∨ ¬ v 476 ∨ ¬ v 378 ∨ v 443 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b375 : ¬ v 375 := u4x2 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b411)
  have b374 : ¬ v 374 := u4x2 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b411)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b382 : ¬ v 382 := u4x1 (d12819 v h) (neg2 b411) (neg2 b24) (neg2 b17)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b508 : ¬ v 508 := u7x0 (d14473 v h) b374 b375 (neg2 b411) b373 (neg2 b476) (neg2 b61)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b19 : v 19 := u12x7 (d13630 v h) (neg2 b378) b443 b444 b548 b576 (neg2 b75) b21 b508 b507 b20 (neg2 b93)
  exact u4x4 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27) (neg2 b32)

theorem d14725 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 608 ∨ ¬ v 19 ∨ ¬ v 27 ∨ v 16 ∨ v 444 ∨ v 576 ∨ v 575 ∨ v 443 ∨ v 18 ∨ ¬ v 101 ∨ v 607 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b365 : ¬ v 365 := u3x1 h.g25.c2197 (neg2 b414) b16
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b31 : v 31 := u6x0 (d10266 v h) (neg2 b311) b610 b608 (neg2 b101) b607
  exact u4x4 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27) (neg2 b31)

theorem d14726 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u7x0 (d14719 v h) (neg2 b476) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b21 : ¬ v 21 := u10x0 (d14720 v h) (neg2 b27) (neg2 b24) b444 b576 (neg2 b476) b18 (neg2 b29) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u11x0 (d14724 v h) b21 (neg2 b27) (neg2 b24) b373 (neg2 b476) (neg2 b378) b443 b20 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u11x1 (d14723 v h) b411 (neg2 b27) b16 (neg2 b24) b444 b576 (neg2 b476) b18 b6 (neg2 b69)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b19 : v 19 := u11x0 (d13098 v h) b20 (neg2 b378) b373 b7 (neg2 b93) b576 b444 (neg2 b137) b18 (neg2 b69)
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b543 : ¬ v 543 := u3x0 h.g31.c2717 (neg2 b382) b16
  have b414 : ¬ v 414 := u13x0 (d14725 v h) b608 (neg2 b19) (neg2 b27) b16 b444 b576 b575 b443 b18 (neg2 b101) b607 (neg2 b93)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b544 : v 544 := u13x2 (d12995 v h) b414 b443 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b329 : ¬ v 329 := u5x3 (d5657 v h) b18 b444 b443 (neg2 b281)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  exact u8x8 (d14569 v h) b329 (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60

theorem d14727 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 30 ∨ v 78 ∨ ¬ v 73 ∨ v 18 ∨ v 208 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  exact u6x6 (d9812 v h) b78 (neg2 b73) b149 b147 b148 b18

theorem d14728 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 411 ∨ v 444 ∨ v 576 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d14729 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 19 ∨ ¬ v 377 ∨ v 27 ∨ v 16 ∨ ¬ v 24 ∨ v 444 ∨ v 18 ∨ ¬ v 101 ∨ v 607 ∨ v 6 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b610 : v 610 := u6x2 (d10268 v h) b27 (neg2 b287) b608 (neg2 b101) b607
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  exact u3x3 h.g25.c2197 (neg2 b414) (neg2 b365) b16

theorem d14730 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b8 : v 8 := u7x0 (d14719 v h) (neg2 b476) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b27 : ¬ v 27 := u7x0 (d14726 v h) (neg2 b476) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b66 : v 66 := u12x0 (d14729 v h) (neg2 b19) (neg2 b377) b27 b16 (neg2 b24) b444 b18 (neg2 b101) b607 b6 b60
  have b544 : ¬ v 544 := u3x0 h.g31.c2726 (neg2 b66) b16
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b414 : v 414 := u13x0 (d12995 v h) b443 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b5 : ¬ v 5 := u4x0 h.g0.c46 (neg2 b15) (neg2 b19) (neg2 b24)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : ¬ v 287 := u12x0 (d13022 v h) b6 (neg2 b414) b544 (neg2 b4) b373 b5 b543 (neg2 b378) b7 (neg2 b85) (neg2 b2)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d14731 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 576 ∨ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 20 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b411 : v 411 := u7x1 (d13720 v h) b576 b8 b476 b18 b20 (neg2 b69)
  exact u3x3 h.g24.c2168 (neg2 b411) (neg2 b378) b8

theorem d14732 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 14 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 57 ∨ v 79 ∨ v 508 ∨ v 33 ∨ v 124 ∨ v 119 ∨ ¬ v 29 ∨ v 179 ∨ v 25 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b58 : v 58 := u10x0 (d14242 v h) b119 b25 (neg2 b27) b124 (neg2 b35) (neg2 b75) (neg2 b74) b33 b91
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b1 : v 1 := u6x2 (d14030 v h) (neg2 b58) b9 b508 b33 (neg2 b84)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d14733 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ v 576 ∨ ¬ v 14 ∨ v 79 ∨ ¬ v 61 ∨ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 33 ∨ v 20 ∨ v 25 ∨ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b8 : v 8 := u7x0 (d14731 v h) b576 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u17x0 (d14732 v h) (neg2 b27) (neg2 b35) (neg2 b14) (neg2 b75) (neg2 b74) (neg2 b57) b79 b508 b33 b124 b119 (neg2 b29) b179 b25 b138 (neg2 b69)
  have b7 : v 7 := u8x4 (d13727 v h) b576 b26 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b78 : v 78 := u9x0 (d14405 v h) b159 b154 b34 (neg2 b35) b26 (neg2 b27) (neg2 b61) b92
  exact u9x9 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 (neg2 b85) b333 b285 b330 b282

theorem d14734 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c730 (neg2 b61)
  have b74 : v 74 := u2x0 h.g11.c1006 (neg2 b61)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b8 : v 8 := u7x0 (d14731 v h) b576 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u5x0 (d8224 v h) b193 b172 b192 (neg2 b444)
  have b27 : ¬ v 27 := u14x0 (d14733 v h) (neg2 b35) b576 (neg2 b14) b79 (neg2 b61) b476 (neg2 b378) b18 b33 b20 b25 b92 (neg2 b69)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b10 : ¬ v 10 := u4x0 h.g2.c220 (neg2 b14) (neg2 b29) (neg2 b31)
  have b5 : ¬ v 5 := u6x3 (d6855 v h) b10 b27 (neg2 b8) (neg2 b3) (neg2 b2)
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d14735 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 78 ∨ v 8 ∨ ¬ v 27 ∨ v 508 ∨ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 33 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b7 : v 7 := u12x3 (d13979 v h) b20 (neg2 b21) (neg2 b378) b19 b18 b8 b476 b33 b5 (neg2 b17) (neg2 b69)
  exact u16x16 (d14019 v h) b20 (neg2 b29) b189 (neg2 b102) b508 (neg2 b36) b10 b411 (neg2 b7) b19 b18 b8 b476 b507 b5 (neg2 b69)

theorem d14736 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 7 ∨ v 80 ∨ ¬ v 377 ∨ v 8 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b444 : ¬ v 444 := u6x0 (d14734 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : ¬ v 13 := u20x3 (d13965 v h) b80 b25 (neg2 b27) b444 (neg2 b377) (neg2 b576) b20 (neg2 b378) (neg2 b102) b7 (neg2 b85) (neg2 b2) b443 b8 b476 b33 b91 (neg2 b17) (neg2 b69)
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d14737 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 612 ∨ ¬ v 64 ∨ ¬ v 379 ∨ v 78 ∨ ¬ v 74 ∨ ¬ v 27 ∨ v 508 ∨ v 476 ∨ v 33 ∨ v 154 ∨ ¬ v 102 ∨ ¬ v 29 ∨ v 25 ∨ ¬ v 2 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b373 : v 373 := u10x1 (d14088 v h) b9 (neg2 b102) b33 b612 (neg2 b379) b508 b475 b476 b25
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d14738 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 544 ∨ v 8 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b5 : ¬ v 5 := u16x0 (d14737 v h) b612 (neg2 b64) (neg2 b379) b78 (neg2 b74) (neg2 b27) b508 b476 b33 b154 (neg2 b102) (neg2 b29) b25 (neg2 b2) b153
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b7 : v 7 := u11x1 (d14736 v h) b5 b80 (neg2 b377) b8 (neg2 b27) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b58 : ¬ v 58 := u8x1 (d13953 v h) b1 (neg2 b65) b328 b280 b279 b327 (neg2 b84)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  exact u6x6 (d9844 v h) b79 (neg2 b75) b193 b194 b35 b192

theorem d14739 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 8 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b80 : v 80 := u9x0 (d14738 v h) (neg2 b544) b8 (neg2 b27) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b28 : v 28 := u12x1 (d13877 v h) (neg2 b80) b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b35 : ¬ v 35 := u4x2 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b36)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b31 : ¬ v 31 := u4x1 h.g5.c441 (neg2 b28) (neg2 b36) (neg2 b39)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b117 : v 117 := u6x3 (d9792 v h) (neg2 b80) (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : ¬ v 38 := u4x3 h.g5.c440 (neg2 b28) (neg2 b30) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b612 : ¬ v 612 := u3x0 h.g39.c3442 (neg2 b64) b38
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b5 : ¬ v 5 := u16x0 (d14737 v h) b612 (neg2 b64) (neg2 b379) b78 (neg2 b74) (neg2 b27) b508 b476 b33 b154 (neg2 b102) (neg2 b29) b25 (neg2 b2) b153
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d14740 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b21 : ¬ v 21 := u12x0 (d14735 v h) b78 b8 (neg2 b27) b508 b476 (neg2 b378) b18 b33 b20 (neg2 b17) (neg2 b69)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b544 : ¬ v 544 := u8x0 (d14739 v h) b8 (neg2 b27) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x5 (d12669 v h) b62 b475 b6 b8 b544 (neg2 b85) b20
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b540 : ¬ v 540 := u3x0 h.g31.c2684 (neg2 b65) b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d14741 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 7 ∨ ¬ v 4 ∨ v 544 ∨ ¬ v 27 ∨ v 444 ∨ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 33 ∨ v 20 ∨ v 475 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b26 : v 26 := u8x1 (d13727 v h) b576 b476 (neg2 b378) b7 b18 b20 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b26) (neg2 b29)
  have b63 : ¬ v 63 := u8x1 (d13926 v h) b9 b1 (neg2 b378) b7 b475 b476 (neg2 b84)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b477 : v 477 := u7x0 (d10375 v h) b476 b475 (neg2 b509) b208 b207 b206
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  exact u12x12 (d13072 v h) (neg2 b546) b413 (neg2 b477) b33 (neg2 b4) (neg2 b378) (neg2 b509) b7 (neg2 b2) (neg2 b137) (neg2 b102) (neg2 b69)

theorem d14742 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 544 ∨ ¬ v 8 ∨ ¬ v 27 ∨ v 444 ∨ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 33 ∨ v 20 ∨ v 475 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b62 : ¬ v 62 := u7x3 (d14605 v h) b7 (neg2 b378) b1 b476 b475 (neg2 b84)
  have b576 : v 576 := u14x0 (d14741 v h) b7 (neg2 b4) b544 (neg2 b27) b444 b476 (neg2 b378) b18 b33 b20 b475 b138 (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b72 : ¬ v 72 := u12x3 (d14681 v h) (neg2 b576) b1 (neg2 b4) b7 b62 b184 b475 b182 (neg2 b2) b6 (neg2 b84)
  exact u2x2 h.g8.c734 b72 (neg2 b65)

theorem d14743 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 8 ∨ ¬ v 378 ∨ v 192 ∨ v 20 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b58 : ¬ v 58 := u2x1 h.g24.c2159 (neg2 b411)
  have b79 : ¬ v 79 := u2x1 h.g24.c2161 (neg2 b411)
  have b81 : ¬ v 81 := u2x1 h.g24.c2163 (neg2 b411)
  have b7 : v 7 := u5x1 (d14092 v h) (neg2 b411) (neg2 b378) (neg2 b137) (neg2 b69)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d14744 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 8 ∨ ¬ v 27 ∨ v 444 ∨ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 33 ∨ v 20 ∨ v 475 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b411 : ¬ v 411 := u7x0 (d14743 v h) (neg2 b8) (neg2 b378) b192 b20 b6 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b4 : ¬ v 4 := u13x0 (d14742 v h) b544 (neg2 b8) (neg2 b27) b444 b476 (neg2 b378) b18 b33 b20 b475 b6 (neg2 b69)
  exact u8x8 (d14573 v h) b4 b411 b18 b544 b444 (neg2 b85) b6 b60

theorem d14745 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 576 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 72 ∨ ¬ v 57 ∨ ¬ v 8 ∨ ¬ v 27 ∨ v 476 ∨ ¬ v 378 ∨ v 18 ∨ v 33 ∨ v 20 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b26 : v 26 := u8x1 (d13727 v h) b576 b476 (neg2 b378) b7 b18 b20 (neg2 b69)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b35 : ¬ v 35 := u17x2 (d14732 v h) (neg2 b26) (neg2 b27) (neg2 b14) (neg2 b75) (neg2 b74) (neg2 b57) b79 b508 b33 b124 b119 (neg2 b29) b179 b25 b138 (neg2 b69)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u6x6 (d9844 v h) b79 (neg2 b75) b193 b194 b35 b192

theorem d14746 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 19 ∨ v 576 ∨ ¬ v 544 ∨ v 411 ∨ ¬ v 27 ∨ v 444 ∨ v 18 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b414 : ¬ v 414 := u13x0 (d14725 v h) b608 (neg2 b19) (neg2 b27) b16 b444 b576 b575 b443 b18 (neg2 b101) b607 (neg2 b93)
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d14747 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 27 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14734 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b8 : v 8 := u7x0 (d14740 v h) (neg2 b27) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b544 : v 544 := u12x0 (d14744 v h) (neg2 b8) (neg2 b27) b444 b476 (neg2 b378) b18 b33 b20 b475 b6 (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b411 : ¬ v 411 := u7x0 (d14743 v h) (neg2 b8) (neg2 b378) b192 b20 b6 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b7 : v 7 := u16x0 (d14745 v h) b576 (neg2 b75) (neg2 b74) (neg2 b72) (neg2 b57) (neg2 b8) (neg2 b27) b476 (neg2 b378) b18 b33 b20 b25 b6 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b24 : ¬ v 24 := u11x0 (d14746 v h) (neg2 b19) b576 (neg2 b544) b411 (neg2 b27) b444 b18 b25 (neg2 b17) (neg2 b69)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b80 : v 80 := u6x0 (d9864 v h) (neg2 b73) b224 b223 b20 b222
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b379 : v 379 := u2x0 h.g29.c2531 (neg2 b80)
  have b608 : ¬ v 608 := u2x0 h.g38.c3395 (neg2 b80)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b9 : v 9 := u10x0 (d14088 v h) b373 (neg2 b102) b33 b612 (neg2 b379) b508 b475 b476 b25
  have b28 : v 28 := u11x3 (d6116 v h) b24 b475 b607 b575 b20 (neg2 b101) (neg2 b93) b576 b476 b608
  exact u4x4 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b28) (neg2 b29)

theorem d14748 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : ¬ v 444 := u6x0 (d14734 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b8 : v 8 := u7x0 (d14740 v h) (neg2 b27) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b544 : v 544 := u12x0 (d14744 v h) (neg2 b8) (neg2 b27) b444 b476 (neg2 b378) b18 b33 b20 b475 b6 (neg2 b69)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b74 : v 74 := u2x0 h.g11.c1009 (neg2 b64)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b576 : v 576 := u7x0 (d14747 v h) (neg2 b27) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b14 : v 14 := u3x2 h.g31.c2725 (neg2 b544) (neg2 b65)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b26 : ¬ v 26 := u17x0 (d14732 v h) (neg2 b27) (neg2 b35) (neg2 b14) (neg2 b75) (neg2 b74) (neg2 b57) b79 b508 b33 b124 b119 (neg2 b29) b179 b25 b138 (neg2 b69)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b21 : ¬ v 21 := u8x0 (d14727 v h) (neg2 b30) b78 (neg2 b73) b18 b208 (neg2 b17) (neg2 b69)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b5 : ¬ v 5 := u16x0 (d14737 v h) b612 (neg2 b64) (neg2 b379) b78 (neg2 b74) (neg2 b27) b508 b476 b33 b154 (neg2 b102) (neg2 b29) b25 (neg2 b2) b153
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b1 : v 1 := u8x0 (d12363 v h) b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d14749 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : ¬ v 27 := u6x0 (d14748 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b444 : ¬ v 444 := u6x0 (d14734 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b576 : v 576 := u7x1 (d14731 v h) b8 b476 (neg2 b378) b18 b20 (neg2 b69)
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b13 : ¬ v 13 := u13x1 (d14003 v h) b27 (neg2 b74) b79 b444 b189 b411 b475 b187 (neg2 b2) b18 b476 b60
  have b80 : v 80 := u9x3 (d13633 v h) b87 b94 b8 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b28 : v 28 := u12x1 (d13877 v h) (neg2 b80) b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b39 : ¬ v 39 := u4x3 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36)
  have b612 : v 612 := u10x4 (d14088 v h) b9 b373 (neg2 b102) b33 (neg2 b379) b508 b475 b476 b25
  exact u3x3 h.g39.c3443 (neg2 b612) (neg2 b65) b39

theorem d14750 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 411 ∨ ¬ v 8 ∨ v 27 ∨ v 444 ∨ v 476 ∨ v 18 ∨ v 33 ∨ v 20 ∨ v 475 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b26 : v 26 := u8x0 (d14688 v h) b411 b27 b18 b476 b444 b475 b60
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b26) (neg2 b29)
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b74 : v 74 := u5x0 (d14022 v h) b9 b1 b33 (neg2 b84)
  have b5 : ¬ v 5 := u6x3 (d6855 v h) b10 b27 (neg2 b8) (neg2 b3) (neg2 b2)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b13 : ¬ v 13 := u13x1 (d14003 v h) b27 (neg2 b74) b79 b444 b189 b411 b475 b187 (neg2 b2) b18 b476 b60
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d14751 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 72 ∨ ¬ v 57 ∨ ¬ v 74 ∨ v 411 ∨ ¬ v 8 ∨ v 27 ∨ v 444 ∨ v 476 ∨ v 18 ∨ ¬ v 29 ∨ v 189 ∨ v 184 ∨ v 179 ∨ v 475 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b13 : ¬ v 13 := u13x1 (d14003 v h) b27 (neg2 b74) b79 b444 b189 b411 b475 b187 (neg2 b2) b18 b476 b60
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b10 : ¬ v 10 := u4x0 h.g2.c220 (neg2 b14) (neg2 b29) (neg2 b31)
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  exact u6x6 (d6855 v h) b10 b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d14752 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b378 : v 378 := u6x0 (d14718 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b476 : ¬ v 476 := u6x0 (d14730 v h) (neg2 b378) b18 b25 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u6x0 (d14734 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b27 : ¬ v 27 := u6x0 (d14748 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b8 : v 8 := u6x0 (d14749 v h) b18 b33 b25 (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u7x0 (d14743 v h) (neg2 b8) (neg2 b378) b192 b20 b6 (neg2 b69)
  have b4 : ¬ v 4 := u12x0 (d14750 v h) b411 (neg2 b8) b27 b444 b476 b18 b33 b20 b475 b138 (neg2 b69)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b57 : v 57 := u2x0 h.g7.c595 (neg2 b64)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b330 : ¬ v 330 := u2x0 h.g19.c1712 (neg2 b64)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b79 : v 79 := u17x0 (d14751 v h) (neg2 b72) (neg2 b57) (neg2 b74) b411 (neg2 b8) b27 b444 b476 b18 (neg2 b29) b189 b184 b179 b475 b6 (neg2 b69)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b331 : ¬ v 331 := u3x0 h.g19.c1725 (neg2 b79) b18
  have b7 : v 7 := u11x2 (d14064 v h) (neg2 b79) (neg2 b57) b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b224 : v 224 := u6x2 (d9865 v h) (neg2 b79) (neg2 b73) b223 b20 b222
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b19 : ¬ v 19 := u8x5 (d14569 v h) b329 (neg2 b382) (neg2 b377) b16 (neg2 b24) b6 b60
  exact u9x9 (d10522 v h) b6 b288 (neg2 b93) b19 (neg2 b79) b336 b340 b292 (neg2 b85)

theorem d14753 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 378 ∨ ¬ v 24 ∨ ¬ v 476 ∨ v 90 ∨ v 89 ∨ v 4 ∨ ¬ v 18 ∨ v 304 ∨ ¬ v 29 ∨ v 352 ∨ v 507 ∨ ¬ v 101 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b324 : ¬ v 324 := u3x0 h.g19.c1673 (neg2 b74) b25
  have b276 : ¬ v 276 := u3x0 h.g15.c1301 (neg2 b74) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b21 : ¬ v 21 := u4x0 h.g4.c333 (neg2 b24) (neg2 b29) (neg2 b32)
  have b26 : ¬ v 26 := u4x2 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b32)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b299 : ¬ v 299 := u6x1 (d10035 v h) b89 b301 b300 b303 b304
  have b347 : ¬ v 347 := u6x2 (d10091 v h) b90 b352 b349 b351 b348
  have b281 : ¬ v 281 := u6x1 (d10014 v h) b89 b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  have b377 : ¬ v 377 := u5x1 (d9904 v h) b60 b6 b422 b421
  have b61 : ¬ v 61 := u7x6 (d14473 v h) (neg2 b508) b374 b375 (neg2 b411) b373 (neg2 b476)
  exact u2x2 h.g26.c2275 b377 b61

theorem d14754 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 476 ∨ ¬ v 18 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b79 : ¬ v 79 := u2x1 h.g27.c2404 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b94 : ¬ v 94 := u16x0 (d14753 v h) b378 (neg2 b24) (neg2 b476) b90 b89 b4 (neg2 b18) b304 (neg2 b29) b352 b507 (neg2 b101) b25 b6 (neg2 b69)
  have b7 : v 7 := u10x1 (d13556 v h) b94 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b8 : v 8 := u9x2 (d13633 v h) b87 b94 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u5x5 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)

theorem d14755 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 58 ∨ ¬ v 14 ∨ v 327 ∨ v 279 ∨ ¬ v 27 ∨ v 214 ∨ v 249 ∨ v 254 ∨ v 80 ∨ ¬ v 62 ∨ ¬ v 74 ∨ v 1 ∨ v 33 ∨ v 124 ∨ v 328 ∨ v 280 ∨ v 119 ∨ v 25 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b70 : ¬ v 70 := u2x0 (d9092 v h) b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d14756 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 81 ∨ ¬ v 7 ∨ ¬ v 30 ∨ v 58 ∨ ¬ v 14 ∨ ¬ v 94 ∨ v 249 ∨ v 254 ∨ ¬ v 75 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 33 ∨ v 208 ∨ v 252 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b95 : ¬ v 95 := u5x3 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b38) (neg2 b94)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d14757 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 79 ∨ ¬ v 7 ∨ ¬ v 30 ∨ v 58 ∨ ¬ v 14 ∨ ¬ v 94 ∨ v 249 ∨ v 254 ∨ ¬ v 75 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 33 ∨ v 20 ∨ v 252 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b13 : ¬ v 13 := u16x0 (d14756 v h) b81 (neg2 b7) (neg2 b30) b58 (neg2 b14) (neg2 b94) b249 b254 (neg2 b75) (neg2 b72) (neg2 b57) b33 b208 b252 (neg2 b69)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d14758 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 34 ∨ v 23 ∨ v 8 ∨ v 443 ∨ v 575 ∨ ¬ v 378 ∨ v 444 ∨ v 576 ∨ ¬ v 62 ∨ v 4 ∨ v 208 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b10 : v 10 := u10x3 (d14451 v h) b4 b508 (neg2 b379) (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  exact u8x8 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b23 b21 (neg2 b93)

theorem d14759 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 476 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b378 : v 378 := u6x0 (d14754 v h) (neg2 b476) (neg2 b18) b25 (neg2 b17) (neg2 b69)
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b218 : v 218 := u11x5 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b20 (neg2 b3) b8 (neg2 b17) b223
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b7 : v 7 := u21x0 (d14755 v h) b58 (neg2 b14) b327 b279 (neg2 b27) b214 b249 b254 b80 (neg2 b62) (neg2 b74) b1 b33 b124 b328 b280 b119 b25 b6 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b81 : ¬ v 81 := u14x0 (d14758 v h) b34 b23 b8 b443 b575 (neg2 b378) b444 b576 (neg2 b62) b4 b208 (neg2 b17) (neg2 b69)
  have b13 : ¬ v 13 := u16x0 (d14756 v h) b81 (neg2 b7) (neg2 b30) b58 (neg2 b14) (neg2 b94) b249 b254 (neg2 b75) (neg2 b72) (neg2 b57) b33 b208 b252 (neg2 b69)
  have b79 : v 79 := u16x1 (d14757 v h) b81 (neg2 b7) (neg2 b30) b58 (neg2 b14) (neg2 b94) b249 b254 (neg2 b75) (neg2 b72) (neg2 b57) b33 b20 b252 (neg2 b69)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b21 : ¬ v 21 := u8x3 (d14326 v h) (neg2 b2) b81 (neg2 b24) (neg2 b57) b248 (neg2 b18) b247
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b63 : v 63 := u9x0 (d13744 v h) b21 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b35 : ¬ v 35 := u9x1 (d14553 v h) b78 b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b19 : v 19 := u9x3 (d10522 v h) b6 b288 (neg2 b93) (neg2 b79) b336 b340 b292 (neg2 b85)
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b317 : ¬ v 317 := u6x0 (d10138 v h) b16 b546 b544 b543 (neg2 b85)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14760 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 27 ∨ ¬ v 476 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b312 : ¬ v 312 := u2x0 h.g18.c1564 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b70 : ¬ v 70 := u2x0 (d9092 v h) b6
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b26 : ¬ v 26 := u11x1 (d12767 v h) (neg2 b17) (neg2 b476) b540 (neg2 b101) (neg2 b2) b20 b223 (neg2 b18) (neg2 b73) (neg2 b69)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b81 : ¬ v 81 := u10x2 (d10540 v h) b7 b280 (neg2 b62) b1 b70 b328 b279 b33 b327
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b152 : v 152 := u10x1 (d14167 v h) (neg2 b94) b154 b334 b286 b26 b90 (neg2 b85) b4 (neg2 b62)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  have b14 : ¬ v 14 := u21x2 (d14755 v h) b7 b58 b327 b279 (neg2 b27) b214 b249 b254 b80 (neg2 b62) (neg2 b74) b1 b33 b124 b328 b280 b119 b25 b6 (neg2 b69)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b28 : ¬ v 28 := u4x0 h.g5.c440 (neg2 b30) (neg2 b36) (neg2 b38)
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b382 : v 382 := u2x0 h.g37.c3250 (neg2 b79)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b19 : v 19 := u9x3 (d10522 v h) b6 b288 (neg2 b93) (neg2 b79) b336 b340 b292 (neg2 b85)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d14761 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 34 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 249 ∨ v 373 ∨ ¬ v 72 ∨ ¬ v 57 ∨ ¬ v 18 ∨ v 33 ∨ v 100 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b63 : v 63 := u8x0 (d13819 v h) b9 b1 b33 b34 (neg2 b18) (neg2 b17) (neg2 b69)
  have b81 : v 81 := u6x0 (d9880 v h) (neg2 b57) b248 b249 b9 b247
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d14762 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 79 ∨ ¬ v 8 ∨ v 575 ∨ v 576 ∨ ¬ v 62 ∨ v 90 ∨ v 89 ∨ ¬ v 102 ∨ ¬ v 36 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  exact u10x10 (d14176 v h) b39 b361 b313 (neg2 b102) b575 b90 b89 b576 (neg2 b62) (neg2 b93)

theorem d14763 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 79 ∨ ¬ v 7 ∨ v 575 ∨ v 576 ∨ ¬ v 62 ∨ v 90 ∨ v 89 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 36 ∨ ¬ v 2 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  exact u10x10 (d14176 v h) b39 b361 b313 (neg2 b102) b575 b90 b89 b576 (neg2 b62) (neg2 b93)

theorem d14764 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 248 ∨ v 253 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 249 ∨ v 254 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 252 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d14765 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 8 ∨ v 575 ∨ v 249 ∨ v 254 ∨ v 59 ∨ ¬ v 62 ∨ ¬ v 18 ∨ v 33 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b79 : v 79 := u13x0 (d14761 v h) b34 (neg2 b7) (neg2 b8) b249 b373 (neg2 b72) (neg2 b57) (neg2 b18) b33 b100 (neg2 b17) (neg2 b69)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b14 : ¬ v 14 := u13x0 (d14762 v h) (neg2 b79) (neg2 b8) b575 b576 (neg2 b62) b90 b89 (neg2 b102) (neg2 b36) (neg2 b3) (neg2 b17) (neg2 b93)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b13 : ¬ v 13 := u13x0 (d14763 v h) (neg2 b79) (neg2 b7) b575 b576 (neg2 b62) b90 b89 (neg2 b18) (neg2 b102) (neg2 b36) (neg2 b2) (neg2 b93)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b81 : v 81 := u11x0 (d14764 v h) b248 b253 (neg2 b7) (neg2 b8) b249 b254 (neg2 b72) (neg2 b57) b252 b247
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b21 : v 21 := u9x4 (d14471 v h) b13 b576 (neg2 b381) b508 b575 b59 b33 (neg2 b93)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b63 : v 63 := u8x0 (d13819 v h) b9 b1 b33 b34 (neg2 b18) (neg2 b17) (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d14766 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b378 : v 378 := u6x0 (d14754 v h) (neg2 b476) (neg2 b18) b25 (neg2 b17) (neg2 b69)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b8 : v 8 := u6x0 (d14759 v h) (neg2 b476) b33 b25 (neg2 b17) (neg2 b69)
  have b7 : ¬ v 7 := u12x0 (d14765 v h) (neg2 b8) b575 b249 b254 b59 (neg2 b62) (neg2 b18) b33 b20 (neg2 b17) (neg2 b69)
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b27 : ¬ v 27 := u7x1 (d14760 v h) b7 (neg2 b476) b33 b25 (neg2 b17) (neg2 b69)
  exact u3x3 h.g10.c908 (neg2 b173) (neg2 b94) b27

theorem d14767 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 8 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b476 : ¬ v 476 := u5x0 (d14766 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b544 : v 544 := u8x4 (d12669 v h) b62 b475 b6 b8 b4 (neg2 b85) b20
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b26 : v 26 := u9x0 (d14368 v h) b25 b62 b20 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b58 : ¬ v 58 := u6x0 (d14030 v h) b9 b1 b508 b33 (neg2 b84)
  have b21 : ¬ v 21 := u9x4 (d13502 v h) (neg2 b29) b444 b62 b443 b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b75 : v 75 := u2x0 h.g13.c1147 (neg2 b64)
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b63 : ¬ v 63 := u9x0 (d13890 v h) b21 b443 b575 b20 b19 b475 b476 (neg2 b93)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b34 : v 34 := u9x3 (d13744 v h) b63 b21 b33 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b35 : ¬ v 35 := u10x5 (d14242 v h) b58 b119 b25 (neg2 b27) b124 (neg2 b75) (neg2 b74) b33 b91
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  exact u18x18 (d13931 v h) b19 b35 b62 b547 b575 b20 (neg2 b2) b21 b7 b194 b508 b443 b444 (neg2 b18) b476 b33 (neg2 b17) (neg2 b69)

theorem d14768 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : ¬ v 476 := u5x0 (d14766 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b544 : v 544 := u8x4 (d12669 v h) b62 b475 b6 b8 b4 (neg2 b85) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b26 : v 26 := u9x0 (d14368 v h) b25 b62 b20 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b27 : ¬ v 27 := u6x0 (d14767 v h) b8 b33 b25 (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b80 : v 80 := u9x3 (d13633 v h) b87 b94 b8 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b28 : v 28 := u12x1 (d13877 v h) (neg2 b80) b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b7 : ¬ v 7 := u4x1 h.g0.c65 (neg2 b2) (neg2 b26) (neg2 b28)
  have b34 : ¬ v 34 := u4x2 h.g5.c429 (neg2 b26) (neg2 b28) (neg2 b36)
  exact u10x10 (d14698 v h) b9 (neg2 b378) b34 b7 (neg2 b18) b476 b33 b475 (neg2 b17) (neg2 b69)

theorem d14769 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 7 ∨ v 476 ∨ v 346 ∨ v 298 ∨ v 297 ∨ v 345 ∨ v 475 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  exact u12x12 (d13790 v h) b7 b345 b297 b476 b346 b298 b343 b342 b295 b294 b475 (neg2 b84)

theorem d14770 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 14 ∨ v 58 ∨ ¬ v 8 ∨ ¬ v 74 ∨ v 119 ∨ ¬ v 36 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : ¬ v 31 := u4x3 h.g2.c217 (neg2 b8) (neg2 b14) (neg2 b28)
  have b30 : ¬ v 30 := u4x1 h.g5.c440 (neg2 b28) (neg2 b36) (neg2 b38)
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d14771 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 86 ∨ v 580 ∨ ¬ v 94 ∨ v 316 ∨ v 364 ∨ v 360 ∨ v 312 ∨ v 39 ∨ v 23 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b313 : ¬ v 313 := u3x0 h.g18.c1581 (neg2 b81) b39
  have b361 : ¬ v 361 := u3x0 h.g22.c1953 (neg2 b81) b39
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d14772 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 253 ∨ v 248 ∨ ¬ v 13 ∨ v 249 ∨ v 254 ∨ ¬ v 14 ∨ ¬ v 72 ∨ ¬ v 57 ∨ v 252 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d14773 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 7 ∨ ¬ v 27 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b476 : ¬ v 476 := u5x0 (d14766 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b8 : v 8 := u5x0 (d14768 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b324 : ¬ v 324 := u3x0 h.g19.c1673 (neg2 b74) b25
  have b276 : ¬ v 276 := u3x0 h.g15.c1301 (neg2 b74) b25
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b312 : ¬ v 312 := u3x0 h.g18.c1571 (neg2 b73) b23
  have b360 : ¬ v 360 := u3x0 h.g22.c1943 (neg2 b73) b23
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b28 : ¬ v 28 := u9x0 (d14770 v h) (neg2 b38) (neg2 b14) b58 (neg2 b8) (neg2 b74) b119 (neg2 b36) b25
  have b80 : ¬ v 80 := u12x3 (d13836 v h) b28 b297 b345 b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b35 : ¬ v 35 := u4x2 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b38)
  have b95 : ¬ v 95 := u5x3 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b38) (neg2 b94)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b81 : v 81 := u11x0 (d14772 v h) b253 b248 (neg2 b13) b249 b254 (neg2 b14) (neg2 b72) (neg2 b57) b252 b247
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b325 : ¬ v 325 := u3x0 h.g19.c1682 (neg2 b81) b33
  have b277 : ¬ v 277 := u3x0 h.g15.c1310 (neg2 b81) b33
  have b313 : ¬ v 313 := u3x0 h.g18.c1581 (neg2 b81) b39
  have b361 : ¬ v 361 := u3x0 h.g22.c1953 (neg2 b81) b39
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b580 : v 580 := u11x5 (d5087 v h) b23 b316 b364 b360 b312 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b59 : ¬ v 59 := u3x1 h.g35.c3099 (neg2 b580) b25
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d14774 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 27 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : ¬ v 476 := u5x0 (d14766 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14769 v h) b7 b476 b346 b298 b297 b345 b475 (neg2 b84)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b72 : ¬ v 72 := u7x0 (d14773 v h) b7 (neg2 b27) b33 b25 (neg2 b17) (neg2 b69)
  have b64 : ¬ v 64 := u2x1 h.g8.c733 b72
  have b59 : ¬ v 59 := u2x1 h.g8.c728 b72
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u8x8 (d12363 v h) b1 b475 b7 b540 b373 b476 (neg2 b378) (neg2 b84)

theorem d14775 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 476 ∨ v 90 ∨ v 89 ∨ v 346 ∨ v 298 ∨ v 297 ∨ v 345 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b293 : ¬ v 293 := u6x3 (d10028 v h) b89 b298 b295 b297 b294
  have b341 : ¬ v 341 := u6x3 (d10084 v h) b90 b342 b343 b345 b346
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d14776 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 34 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b476 : ¬ v 476 := u5x0 (d14766 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14775 v h) b476 b90 b89 b346 b298 b297 b345 b475
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b8 : v 8 := u5x0 (d14768 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b63 : v 63 := u8x0 (d13819 v h) b9 b1 b33 b34 (neg2 b18) (neg2 b17) (neg2 b69)
  have b21 : ¬ v 21 := u7x1 (d13635 v h) b62 b19 (neg2 b18) b20 (neg2 b17) (neg2 b69)
  exact u9x9 (d13890 v h) (neg2 b63) b21 b443 b575 b20 b19 b475 b476 (neg2 b93)

theorem d14777 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 57 ∨ ¬ v 72 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 100 ∨ v 182 ∨ v 6 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d14778 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 27 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b476 : ¬ v 476 := u5x0 (d14766 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14775 v h) b476 b90 b89 b346 b298 b297 b345 b475
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b26 : v 26 := u9x0 (d14368 v h) b25 b62 b20 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  exact u4x4 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d14779 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 79 ∨ v 5 ∨ v 34 ∨ ¬ v 7 ∨ v 575 ∨ ¬ v 8 ∨ v 508 ∨ ¬ v 18 ∨ v 33 ∨ v 100 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b57 : ¬ v 57 := u10x1 (d14777 v h) b79 (neg2 b72) b5 (neg2 b7) (neg2 b8) b100 b182 b6 b177
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b58 : v 58 := u2x1 h.g6.c589 b57
  have b65 : ¬ v 65 := u2x1 h.g7.c596 b57
  have b59 : ¬ v 59 := u2x1 h.g6.c590 b57
  have b63 : ¬ v 63 := u2x1 h.g7.c594 b57
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b21 : v 21 := u9x4 (d14471 v h) b13 b576 (neg2 b381) b508 b575 b59 b33 (neg2 b93)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  exact u9x9 (d12498 v h) (neg2 b21) (neg2 b379) b59 b540 (neg2 b17) (neg2 b299) (neg2 b2) (neg2 b18) (neg2 b84)

theorem d14780 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b476 : ¬ v 476 := u5x0 (d14766 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14775 v h) b476 b90 b89 b346 b298 b297 b345 b475
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b8 : v 8 := u5x0 (d14768 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b7 : v 7 := u6x0 (d14774 v h) (neg2 b27) b33 b25 (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b5 : ¬ v 5 := u6x0 (d14776 v h) b34 b33 b25 (neg2 b17) (neg2 b69)
  have b79 : ¬ v 79 := u6x0 (d14778 v h) (neg2 b27) b33 b25 (neg2 b17) (neg2 b69)
  have b72 : ¬ v 72 := u13x0 (d14779 v h) b79 b5 b34 (neg2 b7) b575 (neg2 b8) b508 (neg2 b18) b33 b100 (neg2 b17) (neg2 b69)
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b64 : ¬ v 64 := u2x1 h.g8.c733 b72
  have b59 : ¬ v 59 := u2x1 h.g8.c728 b72
  have b61 : ¬ v 61 := u2x1 h.g8.c730 b72
  have b63 : ¬ v 63 := u2x1 h.g8.c732 b72
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b21 : v 21 := u9x1 (d13744 v h) b63 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  exact u9x9 (d12498 v h) (neg2 b21) (neg2 b379) b59 b540 (neg2 b17) (neg2 b299) (neg2 b2) (neg2 b18) (neg2 b84)

theorem d14781 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 27 ∨ ¬ v 378 ∨ ¬ v 8 ∨ v 476 ∨ ¬ v 74 ∨ v 1 ∨ ¬ v 18 ∨ v 33 ∨ v 20 ∨ v 25 ∨ v 138 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b58 : ¬ v 58 := u7x0 (d13827 v h) (neg2 b378) b476 b475 b7 b1 (neg2 b84)
  have b75 : v 75 := u7x0 (d14617 v h) b7 b1 (neg2 b378) b476 b475 (neg2 b84)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b79 : ¬ v 79 := u11x0 (d14064 v h) (neg2 b57) b7 b297 b345 b20 b346 b298 b475 b476 (neg2 b84)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b80 : v 80 := u10x5 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) (neg2 b18) b222 (neg2 b2) b212
  have b28 : v 28 := u12x0 (d13836 v h) b297 b345 (neg2 b80) b342 b294 b476 b475 b346 b298 b7 (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b28) (neg2 b29)
  have b5 : ¬ v 5 := u6x3 (d6855 v h) b10 b27 (neg2 b8) (neg2 b3) (neg2 b2)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g5.c440 (neg2 b28) (neg2 b30) (neg2 b36) (neg2 b38)

theorem d14782 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 34 ∨ v 443 ∨ ¬ v 18 ∨ v 33 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b78 : v 78 := u2x1 h.g8.c727 b72
  have b64 : ¬ v 64 := u2x1 h.g8.c733 b72
  have b59 : ¬ v 59 := u2x1 h.g8.c728 b72
  have b61 : ¬ v 61 := u2x1 h.g8.c730 b72
  have b63 : ¬ v 63 := u2x1 h.g8.c732 b72
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b540 : ¬ v 540 := u2x0 h.g31.c2677 b64
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b21 : v 21 := u9x1 (d13744 v h) b63 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  exact u9x9 (d12498 v h) (neg2 b21) (neg2 b379) b59 b540 (neg2 b17) (neg2 b299) (neg2 b2) (neg2 b18) (neg2 b84)

theorem d14783 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b18 : v 18 := u5x0 (d14752 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b476 : ¬ v 476 := u5x0 (d14766 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b8 : v 8 := u5x0 (d14768 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14775 v h) b476 b90 b89 b346 b298 b297 b345 b475
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b27 : ¬ v 27 := u5x0 (d14780 v h) b33 b25 (neg2 b17) (neg2 b69)
  have b7 : v 7 := u13x0 (d14781 v h) b27 (neg2 b378) (neg2 b8) b476 (neg2 b74) b1 (neg2 b18) b33 b20 b25 b138 (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b5 : ¬ v 5 := u6x0 (d14776 v h) b34 b33 b25 (neg2 b17) (neg2 b69)
  have b72 : v 72 := u7x0 (d14782 v h) b34 b443 (neg2 b18) b33 (neg2 b17) (neg2 b69)
  have b79 : v 79 := u13x1 (d14779 v h) (neg2 b72) b5 b34 (neg2 b7) b575 (neg2 b8) b508 (neg2 b18) b33 b100 (neg2 b17) (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2300 (neg2 b79)
  have b379 : v 379 := u2x0 h.g29.c2530 (neg2 b79)
  have b21 : ¬ v 21 := u9x4 (d13502 v h) (neg2 b29) b444 b62 b443 b20 (neg2 b17) (neg2 b18) (neg2 b376)
  have b26 : v 26 := u9x0 (d14368 v h) b25 b62 b20 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b63 : v 63 := u9x0 (d13744 v h) b21 b33 b34 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  exact u8x8 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b373 b1 (neg2 b84)

theorem d14784 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 476 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u4x0 (d14783 v h) b25 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b378 : ¬ v 378 := u6x1 (d14730 v h) (neg2 b476) b18 b25 (neg2 b17) (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  exact u11x11 (d14714 v h) b8 (neg2 b476) (neg2 b24) b58 b78 b80 (neg2 b62) b18 b25 (neg2 b17) (neg2 b69)

theorem d14789 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 476 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u4x0 (d14783 v h) b25 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u5x0 (d14784 v h) (neg2 b476) b25 (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b58 : ¬ v 58 := u8x2 (d14259 v h) (neg2 b101) b1 b25 b327 b279 (neg2 b62) (neg2 b84)
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b38 : ¬ v 38 := u5x2 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b95) (neg2 b94)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b317 : ¬ v 317 := u11x0 (d12671 v h) b321 b543 b373 b16 b544 (neg2 b17) (neg2 b137) (neg2 b18) b318 (neg2 b69)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b610 : v 610 := u5x1 (d10263 v h) b317 b608 (neg2 b101) b607
  have b78 : v 78 := u6x0 (d9820 v h) (neg2 b75) b158 b159 b157 b34
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b414 : v 414 := u7x4 (d12166 v h) (neg2 b78) b286 b4 b285 (neg2 b85) b282
  exact u3x3 h.g25.c2197 (neg2 b414) (neg2 b365) b16

theorem d14790 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u4x0 (d14783 v h) b25 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b218 : v 218 := u11x5 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b20 (neg2 b3) b8 (neg2 b17) b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b18 : v 18 := u5x0 (d14784 v h) (neg2 b476) b25 (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b378 : v 378 := u6x0 (d14754 v h) (neg2 b476) (neg2 b18) b25 (neg2 b17) (neg2 b69)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b81 : ¬ v 81 := u14x0 (d14758 v h) b34 b23 b8 b443 b575 (neg2 b378) b444 b576 (neg2 b62) b4 b208 (neg2 b17) (neg2 b69)
  have b95 : ¬ v 95 := u5x0 (d14789 v h) (neg2 b476) b25 (neg2 b17) (neg2 b69)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b13 : ¬ v 13 := u11x3 (d14772 v h) b81 b253 b248 b249 b254 (neg2 b14) (neg2 b72) (neg2 b57) b252 b247
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b79 : v 79 := u6x0 (d9832 v h) (neg2 b57) b179 b177 b5 b178
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  exact u10x10 (d14176 v h) b39 b361 b313 (neg2 b102) b575 b90 b89 b576 (neg2 b62) (neg2 b93)

theorem d14791 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 9 ∨ v 608 ∨ v 59 ∨ v 40 ∨ ¬ v 379 ∨ v 508 ∨ v 507 ∨ ¬ v 101 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b365 : ¬ v 365 := u5x1 (d10123 v h) b40 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b275 : ¬ v 275 := u5x1 (d10488 v h) b25 b610 b608 (neg2 b101)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  exact u2x2 h.g23.c2109 (neg2 b397) b275

theorem d14792 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 608 ∨ v 59 ∨ v 40 ∨ v 21 ∨ v 5 ∨ v 444 ∨ ¬ v 379 ∨ v 443 ∨ v 508 ∨ v 507 ∨ ¬ v 101 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b509 : v 509 := u10x0 (d14791 v h) b9 b608 b59 b40 (neg2 b379) b508 b507 (neg2 b101) b25
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b375 : v 375 := u5x1 (d10590 v h) b9 b373 (neg2 b299) (neg2 b379)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g23.c2066 (neg2 b375) (neg2 b335) b5

theorem d14793 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u4x0 (d14783 v h) b25 (neg2 b17) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b476 : ¬ v 476 := u4x0 (d14790 v h) b25 (neg2 b17) (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b576 : v 576 := u7x0 (d13720 v h) b411 b8 b476 b18 b20 (neg2 b69)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  have b361 : ¬ v 361 := u2x0 h.g22.c1948 (neg2 b65)
  have b360 : ¬ v 360 := u2x0 h.g22.c1939 (neg2 b65)
  have b72 : v 72 := u2x0 h.g8.c734 (neg2 b65)
  have b73 : v 73 := u2x0 h.g10.c872 (neg2 b65)
  have b74 : v 74 := u2x0 h.g11.c1010 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b300 : ¬ v 300 := u2x0 h.g17.c1476 (neg2 b65)
  have b312 : ¬ v 312 := u2x0 h.g18.c1567 (neg2 b65)
  have b313 : ¬ v 313 := u2x0 h.g18.c1576 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b348 : ¬ v 348 := u2x0 h.g21.c1848 (neg2 b65)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b78 : ¬ v 78 := u11x0 (d14515 v h) b297 b345 b298 b346 b476 b342 b294 b8 b475 (neg2 b85)
  have b379 : v 379 := u11x0 (d14504 v h) b298 b346 b297 b345 b476 b342 b294 b8 b475 (neg2 b85)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b27 : v 27 := u14x6 (d14649 v h) b7 b19 b62 b411 (neg2 b378) b1 b187 b18 b476 b444 b475 (neg2 b2) (neg2 b69)
  have b13 : v 13 := u7x0 (d13608 v h) (neg2 b65) b7 b62 b1 b475 (neg2 b84)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b584 : ¬ v 584 := u3x0 h.g36.c3145 (neg2 b64) b38
  have b80 : ¬ v 80 := u12x0 (d13877 v h) b28 b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b583 : ¬ v 583 := u3x0 h.g36.c3135 (neg2 b379) b37
  have b21 : ¬ v 21 := u10x4 (d13384 v h) b99 b78 b18 b26 b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b95 : ¬ v 95 := u5x2 (d10215 v h) b311 b586 b584 b583
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b580 : v 580 := u5x4 (d10207 v h) b311 b582 b579 (neg2 b94)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b32 : ¬ v 32 := u4x3 h.g4.c335 (neg2 b22) (neg2 b24) (neg2 b30)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b59 : ¬ v 59 := u3x1 h.g35.c3099 (neg2 b580) b25
  have b66 : ¬ v 66 := u3x1 h.g35.c3105 (neg2 b580) b32
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b9 : v 9 := u13x0 (d14792 v h) b608 b59 b40 b21 b5 b444 (neg2 b379) b443 b508 b507 (neg2 b101) b25
  have b10 : ¬ v 10 := u4x2 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b14)
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b347 : ¬ v 347 := u6x2 (d10091 v h) b90 b352 b349 b351 b348
  have b299 : ¬ v 299 := u6x1 (d10035 v h) b89 b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14794 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b20 : ¬ v 20 := u4x0 (d14713 v h) b25 (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b345 : ¬ v 345 := u3x0 h.g20.c1829 (neg2 b93) b20
  have b297 : ¬ v 297 := u3x0 h.g16.c1457 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b298 : ¬ v 298 := u5x0 (d12388 v h) b208 b207 b242 (neg2 b69)
  have b346 : ¬ v 346 := u5x0 (d12661 v h) b207 b208 b242 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b33 : v 33 := u4x0 (d14783 v h) b25 (neg2 b17) (neg2 b69)
  have b75 : v 75 := u4x0 (d9132 v h) (neg2 b3) (neg2 b33) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b476 : ¬ v 476 := u4x0 (d14790 v h) b25 (neg2 b17) (neg2 b69)
  have b62 : ¬ v 62 := u9x0 (d14677 v h) b297 b345 b298 b346 b476 b8 b475 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b443 : ¬ v 443 := u3x0 h.g26.c2294 (neg2 b378) b20
  have b18 : v 18 := u4x0 (d14793 v h) b25 (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u4x0 (d9478 v h) b6 (neg2 b85) b4
  have b544 : v 544 := u8x4 (d12669 v h) b62 b475 b6 b8 b4 (neg2 b85) b20
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b78 : ¬ v 78 := u2x1 h.g31.c2719 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b576 : ¬ v 576 := u7x1 (d14300 v h) (neg2 b544) b34 b159 (neg2 b3) (neg2 b33) (neg2 b17)
  have b72 : v 72 := u2x0 h.g8.c733 (neg2 b64)
  have b73 : v 73 := u2x0 h.g10.c871 (neg2 b64)
  have b294 : ¬ v 294 := u2x0 h.g16.c1430 (neg2 b64)
  have b342 : ¬ v 342 := u2x0 h.g20.c1802 (neg2 b64)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b19 : v 19 := u8x6 (d6887 v h) (neg2 b378) (neg2 b93) b475 b444 b576 b476 b20
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b26 : v 26 := u9x0 (d14368 v h) b25 b62 b20 b443 b444 (neg2 b18) (neg2 b17) (neg2 b376)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b80 : v 80 := u9x3 (d13633 v h) b87 b94 b8 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b28 : v 28 := u12x1 (d13877 v h) (neg2 b80) b476 b298 b346 b297 b475 b345 b294 b342 b8 (neg2 b85)
  have b117 : v 117 := u6x3 (d9792 v h) (neg2 b80) (neg2 b74) b119 b25 b118
  have b30 : ¬ v 30 := u4x1 h.g5.c440 (neg2 b28) (neg2 b36) (neg2 b38)
  exact u2x2 h.g7.c677 (neg2 b117) b30

theorem d14795 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 4 ∨ v 8 ∨ v 507 ∨ ¬ v 476 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 17 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b63 : v 63 := u9x0 (d14484 v h) b10 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  exact u3x3 h.g27.c2430 (neg2 b476) (neg2 b63) b29

theorem d14797 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 476 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  exact u4x4 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d14798 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 63 ∨ v 263 ∨ v 81 ∨ v 8 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b21 : ¬ v 21 := u10x0 (d14795 v h) b4 b8 b507 (neg2 b476) (neg2 b25) (neg2 b3) (neg2 b85) (neg2 b17) b60
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  exact u2x2 h.g14.c1249 (neg2 b264) b32

theorem d14799 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 543 ∨ ¬ v 9 ∨ ¬ v 94 ∨ ¬ v 36 ∨ v 378 ∨ ¬ v 20 ∨ v 18 ∨ v 257 ∨ ¬ v 62 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b354 : ¬ v 354 := u2x0 h.g21.c1890 (neg2 b62)
  have b306 : ¬ v 306 := u2x0 h.g17.c1518 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : ¬ v 102 := u15x3 (d13531 v h) (neg2 b36) b11 (neg2 b22) b355 b307 b544 b354 b306 (neg2 b75) b58 (neg2 b20) b543 (neg2 b17) (neg2 b85)
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d14800 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 7 ∨ ¬ v 36 ∨ v 378 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b4 : v 4 := u9x0 (d14798 v h) b63 b263 b81 b8 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b24 : v 24 := u12x0 (d14799 v h) b543 (neg2 b9) (neg2 b94) (neg2 b36) b378 (neg2 b20) b18 b257 (neg2 b62) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u5x5 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b38) (neg2 b95) (neg2 b94)

theorem d14801 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 36 ∨ v 19 ∨ v 378 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : v 411 := u6x1 (d14728 v h) b19 b444 b576 b18 (neg2 b69)
  exact u4x4 (d12819 v h) (neg2 b411) (neg2 b382) (neg2 b24) (neg2 b17)

theorem d14802 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 34 ∨ ¬ v 94 ∨ ¬ v 36 ∨ v 378 ∨ ¬ v 20 ∨ v 18 ∨ v 257 ∨ ¬ v 62 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b159 : v 159 := u11x1 (d14007 v h) b78 b149 (neg2 b75) (neg2 b73) b34 (neg2 b36) b158 (neg2 b20) b18 b148
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b99 : v 99 := u2x1 h.g9.c833 (neg2 b159)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b243 : v 243 := u5x2 (d10005 v h) (neg2 b99) b10 b242 b241
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d14803 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 27 ∨ v 378 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b208 : v 208 := u9x0 (d14801 v h) (neg2 b36) b19 b378 b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b7 : v 7 := u10x1 (d14800 v h) (neg2 b208) (neg2 b36) b378 (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b4 : v 4 := u9x0 (d14798 v h) b63 b263 b81 b8 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b24 : v 24 := u11x0 (d14802 v h) b34 (neg2 b94) (neg2 b36) b378 (neg2 b20) b18 b257 (neg2 b62) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b154 : ¬ v 154 := u2x0 h.g9.c821 b32
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b35 : ¬ v 35 := u9x1 (d14553 v h) b78 b26 b34 b154 b159 (neg2 b27) (neg2 b62) b92
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d14804 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 4 ∨ ¬ v 102 ∨ v 612 ∨ v 378 ∨ ¬ v 62 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d14805 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 378 ∨ v 8 ∨ v 443 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b4 : v 4 := u9x0 (d14798 v h) b63 b263 b81 b8 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u8x0 (d14804 v h) (neg2 b4) (neg2 b102) b612 b378 (neg2 b62) (neg2 b17) (neg2 b69)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  exact u4x4 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d14806 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b36 : v 36 := u8x0 (d14805 v h) b378 b8 b443 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b27 : ¬ v 27 := u9x1 (d14803 v h) (neg2 b36) b378 (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u17x17 (d14588 v h) b18 (neg2 b16) b159 b149 b340 b292 b411 b243 b213 (neg2 b36) b80 (neg2 b62) b444 b257 (neg2 b20) (neg2 b17) (neg2 b69)

theorem d14807 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 149 ∨ ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u10x0 (d14795 v h) b4 b8 b507 (neg2 b476) (neg2 b25) (neg2 b3) (neg2 b85) (neg2 b17) b60
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b29 : ¬ v 29 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b25)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b34 : v 34 := u16x0 (d14243 v h) b158 b4 (neg2 b36) (neg2 b102) b149 (neg2 b85) b333 b285 b18 (neg2 b20) b330 b282 (neg2 b75) (neg2 b73) b148
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b1 : ¬ v 1 := u10x0 (d14253 v h) b101 (neg2 b3) b217 (neg2 b20) (neg2 b72) (neg2 b57) b80 (neg2 b17) b212
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b5 : ¬ v 5 := u16x4 (d14470 v h) b7 (neg2 b14) b63 b243 b1 b373 (neg2 b27) b80 (neg2 b62) b544 (neg2 b57) b33 b8 b138 (neg2 b69)
  exact u9x9 (d14524 v h) b5 b1 (neg2 b10) (neg2 b14) b179 b63 (neg2 b444) b33 (neg2 b84)

theorem d14808 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 7 ∨ ¬ v 4 ∨ v 8 ∨ ¬ v 476 ∨ v 217 ∨ ¬ v 2 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d14809 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 37 ∨ v 10 ∨ v 259 ∨ v 508 ∨ ¬ v 61 ∨ v 33 ∨ ¬ v 73 ∨ ¬ v 85 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  exact u11x11 (d14503 v h) b37 b303 b351 (neg2 b102) b508 b301 b349 b10 (neg2 b61) b507 (neg2 b85)

theorem d14810 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 101 ∨ ¬ v 94 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d14811 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 24 ∨ ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b4 : v 4 := u10x0 (d14807 v h) b149 (neg2 b208) (neg2 b36) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b9 : v 9 := u7x2 (d13534 v h) b63 b33 b540 b373 b1 (neg2 b84)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b101 : v 101 := u8x0 (d14808 v h) b7 (neg2 b4) b8 (neg2 b476) b217 (neg2 b2) b212
  have b29 : v 29 := u4x0 (d14810 v h) (neg2 b101) (neg2 b94) b242
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b37 : v 37 := u10x1 (d14809 v h) b21 b10 b259 b508 (neg2 b61) b33 (neg2 b73) (neg2 b85) (neg2 b69)
  have b147 : v 147 := u9x0 (d14574 v h) (neg2 b4) b5 b149 b18 b100 (neg2 b62) b6 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b157 : v 157 := u6x4 (d9821 v h) (neg2 b81) (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d14812 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 7 ∨ v 1 ∨ v 259 ∨ v 149 ∨ v 63 ∨ ¬ v 61 ∨ ¬ v 27 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 73 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b37 : v 37 := u10x1 (d14809 v h) b21 b10 b259 b508 (neg2 b61) b33 (neg2 b73) (neg2 b85) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b35 : ¬ v 35 := u4x2 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b37)
  have b9 : ¬ v 9 := u4x1 h.g1.c103 (neg2 b7) (neg2 b36) (neg2 b37)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b5 : ¬ v 5 := u8x6 (d13611 v h) b347 (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b376)
  exact u14x14 (d14020 v h) (neg2 b61) b158 b9 b1 (neg2 b20) b159 b149 b34 b508 (neg2 b36) b18 b33 b5 (neg2 b69)

theorem d14813 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 102 ∨ v 34 ∨ v 612 ∨ v 63 ∨ ¬ v 36 ∨ v 411 ∨ ¬ v 20 ∨ v 507 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d14814 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u7x0 (d14806 v h) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b149 : ¬ v 149 := u2x0 h.g9.c807 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b4 : v 4 := u10x0 (d14807 v h) b149 (neg2 b208) (neg2 b36) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b7 : v 7 := u10x0 (d14811 v h) b24 (neg2 b208) (neg2 b36) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b29 : ¬ v 29 := u15x0 (d14812 v h) (neg2 b7) b1 b259 b149 b63 (neg2 b61) (neg2 b27) (neg2 b36) (neg2 b20) b18 b33 (neg2 b73) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b78 : v 78 := u11x3 (d14658 v h) (neg2 b62) b149 (neg2 b7) (neg2 b36) b159 b18 (neg2 b20) (neg2 b2) b158 b148
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b21 : ¬ v 21 := u12x0 (d14813 v h) (neg2 b102) b34 b612 b63 (neg2 b36) b411 (neg2 b20) b507 (neg2 b3) (neg2 b17) b60
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d14815 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 612 ∨ v 321 ∨ v 369 ∨ v 40 ∨ v 16 ∨ v 63 ∨ v 263 ∨ v 8 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b21 : ¬ v 21 := u10x0 (d14795 v h) b4 b8 b507 (neg2 b476) (neg2 b25) (neg2 b3) (neg2 b85) (neg2 b17) b60
  have b81 : v 81 := u9x3 (d14798 v h) b4 b63 b263 b8 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14816 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 264 ∨ v 508 ∨ ¬ v 61 ∨ ¬ v 94 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 74 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b264 : ¬ v 264 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b81 : v 81 := u6x0 (d9893 v h) (neg2 b74) b264 b262 b29 b263
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  exact u11x11 (d14503 v h) b37 b303 b351 (neg2 b102) b508 b301 b349 b10 (neg2 b61) b507 (neg2 b85)

theorem d14817 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 21 ∨ v 1 ∨ v 576 ∨ v 63 ∨ ¬ v 27 ∨ ¬ v 36 ∨ v 18 ∨ v 33 ∨ ¬ v 62 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b377 : v 377 := u3x0 (d11995 v h) b10 (neg2 b59)
  have b373 : v 373 := u8x5 (d12961 v h) b33 b9 (neg2 b379) b508 b540 b1 (neg2 b84)
  have b7 : v 7 := u3x2 h.g23.c2051 (neg2 b373) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  exact u8x8 (d13611 v h) b347 (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)

theorem d14818 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b366 : ¬ v 366 := u2x0 h.g22.c1982 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b24 : v 24 := u9x0 (d14814 v h) (neg2 b208) (neg2 b36) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b4 : v 4 := u13x0 (d14815 v h) b612 b321 b369 b40 b16 b63 b263 b8 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b21 : ¬ v 21 := u11x0 (d14816 v h) b264 b508 (neg2 b61) (neg2 b94) (neg2 b36) (neg2 b20) b33 (neg2 b74) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b59 : v 59 := u9x6 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b33 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b29 : ¬ v 29 := u14x0 (d14817 v h) (neg2 b5) (neg2 b59) b21 b1 b576 b63 (neg2 b27) (neg2 b36) b18 b33 (neg2 b62) (neg2 b17) (neg2 b69)
  have b81 : v 81 := u6x0 (d9893 v h) (neg2 b74) b264 b262 b29 b263
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d14819 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 184 ∨ v 179 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 8 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b4 : v 4 := u9x2 (d14484 v h) b63 b10 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b1 : ¬ v 1 := u4x0 h.g0.c1 (neg2 b2) (neg2 b3) (neg2 b4)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b59 : ¬ v 59 := u14x2 (d14817 v h) (neg2 b29) (neg2 b5) b21 b1 b576 b63 (neg2 b27) (neg2 b36) b18 b33 (neg2 b62) (neg2 b17) (neg2 b69)
  exact u9x9 (d13853 v h) (neg2 b509) (neg2 b381) b13 b59 b576 b21 b33 b575 (neg2 b93)

theorem d14820 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u7x0 (d14806 v h) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b208 : ¬ v 208 := u8x0 (d14818 v h) (neg2 b36) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b444 : ¬ v 444 := u11x0 (d14819 v h) b184 b179 (neg2 b29) (neg2 b36) b8 b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b347 : ¬ v 347 := u6x2 (d10091 v h) b90 b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b19 : v 19 := u8x3 (d14547 v h) b18 b576 b411 (neg2 b62) b444 b8 (neg2 b69)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  exact u13x13 (d13705 v h) b88 b218 (neg2 b3) b253 b8 b21 b80 (neg2 b73) (neg2 b72) b81 (neg2 b29) (neg2 b17) (neg2 b69)

theorem d14821 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 444 ∨ v 184 ∨ v 189 ∨ v 411 ∨ v 8 ∨ v 18 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b25)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  exact u8x8 (d14547 v h) b18 b576 b411 b19 (neg2 b62) b444 b8 (neg2 b69)

theorem d14822 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u7x0 (d14806 v h) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b411 : ¬ v 411 := u3x0 h.g24.c2168 (neg2 b378) b8
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b208 : ¬ v 208 := u8x0 (d14818 v h) (neg2 b36) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b444 : ¬ v 444 := u11x0 (d14819 v h) b184 b179 (neg2 b29) (neg2 b36) b8 b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b63 : ¬ v 63 := u8x0 (d14820 v h) (neg2 b36) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b79 : v 79 := u10x0 (d14821 v h) b444 b184 b189 b411 b8 b18 (neg2 b476) (neg2 b17) (neg2 b69)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d14823 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 29 ∨ v 10 ∨ v 95 ∨ v 262 ∨ ¬ v 62 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 252 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d14824 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 379 ∨ v 36 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 333 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b25)
  have b4 : v 4 := u10x1 (d14795 v h) (neg2 b21) b8 b507 (neg2 b476) (neg2 b25) (neg2 b3) (neg2 b85) (neg2 b17) b60
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b87 : ¬ v 87 := u4x0 (d7132 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b34 : ¬ v 34 := u4x2 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b39)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b81 : v 81 := u9x0 (d14823 v h) b29 b10 b95 b262 (neg2 b62) (neg2 b25) (neg2 b3) b252
  have b331 : ¬ v 331 := u3x0 h.g19.c1727 (neg2 b81) b34
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d14825 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 63 ∨ v 36 ∨ ¬ v 378 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 62 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  exact u4x4 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d14826 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b378 : v 378 := u7x0 (d14806 v h) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b36 : ¬ v 36 := u7x0 (d14822 v h) (neg2 b20) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b27 : v 27 := u4x2 (d8494 v h) (neg2 b62) b36 b172
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b19 : ¬ v 19 := u4x1 h.g3.c310 (neg2 b17) (neg2 b25) (neg2 b27)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : ¬ v 21 := u10x0 (d14824 v h) (neg2 b379) b36 (neg2 b378) (neg2 b20) b333 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b347 : v 347 := u8x0 (d14825 v h) b63 b36 (neg2 b378) (neg2 b20) b33 (neg2 b62) (neg2 b17)
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b49 : v 49 := u2x1 h.g29.c2585 (neg2 b514)
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d14827 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 8 ∨ v 444 ∨ v 576 ∨ v 18 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : v 19 := u8x3 (d14547 v h) b18 b576 b411 (neg2 b62) b444 b8 (neg2 b69)
  exact u4x4 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25) (neg2 b27)

theorem d14828 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 20 ∨ v 18 ∨ v 257 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b24 : ¬ v 24 := u8x0 (d14827 v h) b8 b444 b576 b18 (neg2 b476) (neg2 b17) (neg2 b69)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u8x1 (d14144 v h) b24 b20 (neg2 b73) b80 b257 (neg2 b17) (neg2 b69)
  have b79 : ¬ v 79 := u6x0 (d9889 v h) (neg2 b73) b259 b21 b257 b258
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  exact u10x10 (d14821 v h) b79 b444 b184 b189 b411 b8 b18 (neg2 b476) (neg2 b17) (neg2 b69)

theorem d14829 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b20 : ¬ v 20 := u6x0 (d14826 v h) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g40.c3638 (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b24 : v 24 := u8x0 (d14144 v h) b81 b20 (neg2 b73) b80 b257 (neg2 b17) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c315 (neg2 b17) (neg2 b24) (neg2 b25)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b411 : ¬ v 411 := u4x0 (d12819 v h) (neg2 b382) (neg2 b24) (neg2 b17)
  have b19 : v 19 := u6x0 (d14728 v h) b411 b444 b576 b18 (neg2 b69)
  have b4 : v 4 := u8x0 (d14573 v h) b411 b18 b544 b444 (neg2 b85) b6 b60
  have b27 : ¬ v 27 := u4x3 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b25)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  exact u12x12 (d14729 v h) b66 (neg2 b19) (neg2 b377) b27 b16 (neg2 b24) b444 b18 (neg2 b101) b607 b6 b60

theorem d14830 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b443 : ¬ v 443 := u3x0 h.g26.c2293 (neg2 b376) b18
  have b20 : ¬ v 20 := u6x0 (d14826 v h) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g3.c312 (neg2 b17) (neg2 b25) (neg2 b29)
  have b63 : ¬ v 63 := u6x0 (d14829 v h) b18 b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b347 : ¬ v 347 := u7x0 (d14522 v h) b18 b10 b576 (neg2 b379) b21 (neg2 b69)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d14831 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b18 : v 18 := u5x0 (d14830 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u10x0 (d14795 v h) b4 b8 b507 (neg2 b476) (neg2 b25) (neg2 b3) (neg2 b85) (neg2 b17) b60
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u5x0 (d14797 v h) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b10 : v 10 := u9x1 (d14484 v h) b63 b4 (neg2 b62) b544 b507 b8 (neg2 b85) b60
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b5 : v 5 := u9x0 (d14524 v h) b1 (neg2 b10) (neg2 b14) b179 b63 (neg2 b444) b33 (neg2 b84)
  exact u16x16 (d14470 v h) b7 (neg2 b14) b63 b243 (neg2 b5) b1 b373 (neg2 b27) b80 (neg2 b62) b544 (neg2 b57) b33 b8 b138 (neg2 b69)

theorem d14832 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 334 ∨ v 286 ∨ v 444 ∨ v 26 ∨ v 4 ∨ ¬ v 476 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b411 : v 411 := u10x3 (d14557 v h) (neg2 b208) b334 b286 b4 b26 (neg2 b476) b444 (neg2 b85) (neg2 b69)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  exact u3x3 h.g24.c2167 (neg2 b411) (neg2 b377) b6

theorem d14833 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 476 ∨ ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b241 : ¬ v 241 := u2x1 h.g40.c3678 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b6 : ¬ v 6 := u3x0 (d14388 v h) (neg2 b17) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : v 25 := u3x0 (d14794 v h) (neg2 b17) (neg2 b69)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b18 : v 18 := u5x0 (d14830 v h) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b21 : ¬ v 21 := u10x0 (d14795 v h) b4 b8 b507 (neg2 b476) (neg2 b25) (neg2 b3) (neg2 b85) (neg2 b17) b60
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  have b444 : ¬ v 444 := u6x0 (d14831 v h) (neg2 b20) b33 (neg2 b476) (neg2 b17) (neg2 b69)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b208 : ¬ v 208 := u9x0 (d14832 v h) b334 b286 b444 b26 b4 (neg2 b476) b6 (neg2 b69)
  have b304 : ¬ v 304 := u7x0 (d12715 v h) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b62 : v 62 := u2x1 h.g27.c2425 (neg2 b476)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b348 : ¬ v 348 := u2x0 h.g21.c1845 (neg2 b62)
  have b318 : ¬ v 318 := u2x0 h.g18.c1610 (neg2 b62)
  have b300 : ¬ v 300 := u2x0 h.g17.c1473 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b301 : ¬ v 301 := u2x0 h.g17.c1485 (neg2 b63)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b59 : ¬ v 59 := u4x3 (d11740 v h) b33 b347 b509
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b95 : ¬ v 95 := u17x5 (d14095 v h) b40 b540 b15 b1 (neg2 b137) b16 b59 b612 (neg2 b508) b543 b544 (neg2 b18) (neg2 b102) b318 (neg2 b17) (neg2 b69)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  exact u2x2 h.g14.c1216 (neg2 b253) b95

end Cached8101.AsymSevenEight
