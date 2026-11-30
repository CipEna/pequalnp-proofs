import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup02

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d5321 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 286 ∨ v 334 ∨ ¬ v 102 ∨ v 29 ∨ v 330 ∨ v 282 ∨ v 135 ∨ v 509 ∨ v 613 ∨ v 336 ∨ v 288 ∨ v 225 ∨ v 261 ∨ v 35 ∨ ¬ v 136 ∨ ¬ v 40 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b461 : ¬ v 461 := u8x0 (d5258 v h) b291 (neg2 b172) b292 b289 b288 (neg2 b9) (neg2 b5)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b281 : v 281 := u9x0 (d5264 v h) b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b228 : v 228 := u24x10 (d5311 v h) b26 b461 (neg2 b94) b227 b27 b262 b340 b292 b229 b29 b336 b288 b225 b261 (neg2 b281) b171 b289 b337 (neg2 b136) (neg2 b40) (neg2 b9) (neg2 b5) (neg2 b2)
  have b444 : v 444 := u17x1 (d5271 v h) (neg2 b94) b286 b334 b330 b282 b340 b292 b26 b27 b336 b288 b135 b4 b6 (neg2 b5) (neg2 b2)
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d5323 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 316 ∨ v 364 ∨ v 360 ∨ v 312 ∨ v 39 ∨ v 31 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 27 ∨ v 29 ∨ v 34 ∨ v 361 ∨ v 313 ∨ ¬ v 78 ∨ ¬ v 13 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b21 : v 21 := u11x8 (d5242 v h) (neg2 b444) b31 (neg2 b94) b27 b39 (neg2 b78) b34 b29 (neg2 b13) (neg2 b2)
  have b580 : ¬ v 580 := u3x0 h.g35.c3101 (neg2 b61) b27
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d5324 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 31 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 27 ∨ ¬ v 102 ∨ v 29 ∨ v 34 ∨ ¬ v 75 ∨ v 35 ∨ ¬ v 281 ∨ v 361 ∨ v 313 ∨ v 289 ∨ v 337 ∨ ¬ v 78 ∨ ¬ v 13 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b336 : ¬ v 336 := u3x0 h.g20.c1764 (neg2 b75) b35
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b312 : ¬ v 312 := u3x0 h.g18.c1573 (neg2 b75) b39
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b444 : ¬ v 444 := u18x0 (d5323 v h) b316 b364 b360 b312 b39 b31 (neg2 b94) (neg2 b86) b27 b29 b34 b361 b313 (neg2 b78) (neg2 b13) (neg2 b9) (neg2 b2)
  have b19 : v 19 := u12x0 (d5256 v h) b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288
  have b23 : ¬ v 23 := u4x3 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b580 : v 580 := u11x5 (d5087 v h) b23 b316 b364 b360 b312 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b508 : ¬ v 508 := u3x0 h.g29.c2558 (neg2 b65) b39
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2571 (neg2 b510) (neg2 b335) b35

theorem d5325 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 316 ∨ v 364 ∨ v 312 ∨ v 360 ∨ v 339 ∨ v 291 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 340 ∨ v 292 ∨ v 29 ∨ v 509 ∨ v 336 ∨ v 288 ∨ v 35 ∨ ¬ v 281 ∨ v 361 ∨ v 313 ∨ v 289 ∨ v 337 ∨ v 579 ∨ v 507 ∨ v 443 ∨ ¬ v 13 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b19 : v 19 := u12x0 (d5256 v h) b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288
  have b23 : ¬ v 23 := u4x3 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b580 : v 580 := u11x5 (d5087 v h) b23 b316 b364 b360 b312 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b63 : ¬ v 63 := u3x1 h.g35.c3103 (neg2 b580) b29
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2571 (neg2 b510) (neg2 b335) b35

theorem d5326 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 37 ∨ ¬ v 102 ∨ v 509 ∨ v 613 ∨ v 35 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d5327 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 29 ∨ v 34 ∨ v 81 ∨ v 35 ∨ ¬ v 136 ∨ ¬ v 40 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b135 : ¬ v 135 := u3x0 h.g8.c749 (neg2 b75) b34
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b281 : v 281 := u9x0 (d5264 v h) b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b613 : ¬ v 613 := u3x0 h.g39.c3446 (neg2 b281) b34
  have b336 : ¬ v 336 := u3x0 h.g20.c1764 (neg2 b75) b35
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b27 : ¬ v 27 := u15x0 (d5320 v h) (neg2 b102) b29 b34 b81 b35 (neg2 b281) b283 b331 (neg2 b136) (neg2 b13) b6 (neg2 b9) (neg2 b5) (neg2 b2)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b461 : ¬ v 461 := u8x0 (d5258 v h) b291 (neg2 b172) b292 b289 b288 (neg2 b9) (neg2 b5)
  have b26 : v 26 := u23x0 (d5321 v h) b27 b286 b334 (neg2 b102) b29 b330 b282 b135 b509 b613 b336 b288 b225 b261 b35 (neg2 b136) (neg2 b40) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b39 : v 39 := u20x0 (d5324 v h) b31 (neg2 b94) (neg2 b86) b27 (neg2 b102) b29 b34 (neg2 b75) b35 (neg2 b281) b361 b313 b289 b337 (neg2 b78) (neg2 b13) (neg2 b9) (neg2 b5) (neg2 b2)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b61 : ¬ v 61 := u7x0 (d5326 v h) b37 (neg2 b102) b509 b613 b35 (neg2 b78)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b19 : v 19 := u12x0 (d5256 v h) b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b19)
  have b454 : v 454 := u5x4 h.g26.c2345 b18 b451 b452 b453
  have b462 : v 462 := u5x4 h.g27.c2367 b21 b459 b460 b461
  have b50 : v 50 := u2x1 h.g26.c2344 (neg2 b454)
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  exact u4x4 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50) (neg2 b53)

theorem d5328 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 34 ∨ v 81 ∨ v 35 ∨ ¬ v 136 ∨ ¬ v 40 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b102 : ¬ v 102 := u12x0 (d5327 v h) b29 b34 b81 b35 (neg2 b136) (neg2 b40) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b172 : v 172 := u5x1 (d4230 v h) (neg2 b243) b35 b170 b171
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b27 : ¬ v 27 := u10x0 (d5310 v h) b88 b29 b81 (neg2 b136) (neg2 b13) b6 (neg2 b9) (neg2 b5) (neg2 b2)
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  exact u4x4 (d4957 v h) (neg2 b207) b170 b171 b27

theorem d5329 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 360 ∨ v 312 ∨ v 185 ∨ v 211 ∨ v 609 ∨ v 477 ∨ v 31 ∨ v 28 ∨ v 27 ∨ v 361 ∨ v 313 ∨ v 607 ∨ v 475 ∨ v 214 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b609 : ¬ v 609 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b87 : ¬ v 87 := u12x0 (d5317 v h) b189 (neg2 b93) b316 b364 b185 b31 b27 b360 b312 b361 b313
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b210 : v 210 := u6x1 h.g12.c1070 b7 b211 b212 b213 b214
  have b57 : ¬ v 57 := u2x1 h.g12.c1058 (neg2 b210)
  have b62 : ¬ v 62 := u2x1 h.g7.c593 b57
  have b66 : ¬ v 66 := u2x1 h.g7.c597 b57
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  exact u3x3 h.g38.c3415 (neg2 b610) (neg2 b341) b28

theorem d5330 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 172 ∨ v 211 ∨ v 206 ∨ v 609 ∨ v 477 ∨ v 581 ∨ v 28 ∨ v 27 ∨ v 336 ∨ v 288 ∨ v 35 ∨ v 453 ∨ v 459 ∨ v 451 ∨ v 171 ∨ v 289 ∨ v 337 ∨ v 607 ∨ v 579 ∨ v 475 ∨ v 443 ∨ v 205 ∨ v 170 ∨ v 214 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b609 : ¬ v 609 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b453 : ¬ v 453 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b459 : ¬ v 459 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b451 : ¬ v 451 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u29x29 (d5316 v h) (neg2 b172) b340 b292 b211 b206 b609 b477 b581 b28 b27 b336 b288 b453 b459 b451 b171 b289 b337 b607 b579 b475 b443 b205 b170 b214 b7 (neg2 b9) (neg2 b5) (neg2 b2)

theorem d5331 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 35 ∨ ¬ v 136 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b281 : v 281 := u9x0 (d5264 v h) b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b40 : v 40 := u8x0 (d5309 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b15 : ¬ v 15 := u8x0 (d5208 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b266 : ¬ v 266 := u2x0 h.g14.c1253 b81
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b336 : ¬ v 336 := u3x0 h.g20.c1764 (neg2 b75) b35
  have b34 : ¬ v 34 := u12x0 (d5319 v h) b81 b35 (neg2 b136) (neg2 b40) b214 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b613 : ¬ v 613 := u3x0 h.g39.c3446 (neg2 b281) b34
  have b585 : ¬ v 585 := u3x0 h.g36.c3149 (neg2 b281) b34
  have b29 : v 29 := u11x0 (d5328 v h) b34 b81 b35 (neg2 b136) (neg2 b40) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b68 : v 68 := u4x3 (d5136 v h) (neg2 b136) b26 b25
  have b80 : ¬ v 80 := u3x1 h.g7.c618 (neg2 b68) b25
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b312 : ¬ v 312 := u3x0 h.g18.c1572 (neg2 b74) b31
  have b360 : ¬ v 360 := u3x0 h.g22.c1944 (neg2 b74) b31
  have b173 : ¬ v 173 := u16x0 (d5329 v h) b360 b312 b185 b211 b609 b477 b31 b28 b27 b361 b313 b607 b475 b214 b7
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b102 : ¬ v 102 := u29x0 (d5330 v h) (neg2 b172) b211 b206 b609 b477 b581 b28 b27 b336 b288 b35 b453 b459 b451 b171 b289 b337 b607 b579 b475 b443 b205 b170 b214 b7 (neg2 b9) (neg2 b5) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b269 : ¬ v 269 := u2x0 h.g14.c1261 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b43 : ¬ v 43 := u9x0 (d5276 v h) b267 (neg2 b136) b269 b266 (neg2 b13) (neg2 b9) (neg2 b5) (neg2 b2)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b516 : v 516 := u5x2 h.g30.c2597 b34 b515 b517 b518
  have b63 : ¬ v 63 := u8x5 (d4152 v h) b37 b585 b613 b614 b586 (neg2 b58) (neg2 b172)
  exact u2x2 h.g29.c2589 (neg2 b516) b63

theorem d5332 (v : Nat → Prop) (h : Inputs v) : v 227 ∨ ¬ v 75 ∨ v 229 ∨ ¬ v 81 ∨ ¬ v 136 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b227 : ¬ v 227 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b226 : ¬ v 226 := u2x0 h.g12.c1102 (neg2 b81)
  have b67 : v 67 := u10x3 (d5286 v h) (neg2 b136) b227 b225 (neg2 b81) b229 (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b36 : v 36 := u6x0 h.g12.c1112 b225 b226 b227 b228 b229
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d5333 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 94 ∨ v 304 ∨ v 352 ∨ ¬ v 74 ∨ v 29 ∨ v 349 ∨ v 301 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b350 : ¬ v 350 := u3x0 h.g21.c1868 (neg2 b87) b29
  have b302 : ¬ v 302 := u3x0 h.g17.c1496 (neg2 b87) b29
  exact u12x12 (d5078 v h) (neg2 b74) b304 b352 b351 b303 b302 b350 b29 b349 b301 b507 b508

theorem d5334 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 304 ∨ v 352 ∨ v 229 ∨ ¬ v 74 ∨ v 581 ∨ v 31 ∨ v 29 ∨ v 349 ∨ v 301 ∨ ¬ v 81 ∨ ¬ v 136 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b87 : ¬ v 87 := u10x0 (d5333 v h) (neg2 b94) b304 b352 (neg2 b74) b29 b349 b301 b508 b507
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b75 : ¬ v 75 := u9x1 (d5332 v h) b227 b229 (neg2 b81) (neg2 b136) (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b65 : ¬ v 65 := u2x1 h.g13.c1148 b75
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b359 : ¬ v 359 := u8x0 (d5120 v h) b31 b29 b39 b475 b531 b532 b476
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d5335 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 593 ∨ v 590 ∨ v 302 ∨ v 350 ∨ v 304 ∨ v 352 ∨ ¬ v 74 ∨ v 29 ∨ v 349 ∨ v 301 ∨ v 508 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b593 : ¬ v 593 := fun z => rejected (Or.inr (Or.inl z))
  have b590 : ¬ v 590 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b591 : ¬ v 591 := u2x0 h.g36.c3208 (neg2 b78)
  have b587 : ¬ v 587 := u2x0 h.g36.c3166 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b96 : ¬ v 96 := u4x0 (d4244 v h) b588 b587 b590
  have b97 : ¬ v 97 := u4x0 (d4245 v h) b593 b591 b592
  have b303 : ¬ v 303 := u2x0 h.g17.c1499 b96
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  exact u12x12 (d5078 v h) (neg2 b74) b304 b352 b351 b303 b302 b350 b29 b349 b301 b507 b508

theorem d5336 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 211 ∨ v 206 ∨ ¬ v 74 ∨ v 581 ∨ v 31 ∨ v 209 ∨ v 29 ∨ v 37 ∨ ¬ v 81 ∨ v 361 ∨ v 313 ∨ ¬ v 136 ∨ v 214 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b360 : ¬ v 360 := u3x0 h.g22.c1944 (neg2 b74) b31
  have b312 : ¬ v 312 := u3x0 h.g18.c1572 (neg2 b74) b31
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b94 : ¬ v 94 := u16x0 (d5334 v h) b304 b352 b229 (neg2 b74) b581 b31 b29 b349 b301 (neg2 b81) (neg2 b136) (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b350 : ¬ v 350 := u3x0 h.g21.c1868 (neg2 b87) b29
  have b302 : ¬ v 302 := u3x0 h.g17.c1496 (neg2 b87) b29
  have b362 : ¬ v 362 := u3x0 h.g22.c1959 (neg2 b87) b31
  have b314 : ¬ v 314 := u3x0 h.g18.c1587 (neg2 b87) b31
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b311 : ¬ v 311 := u5x1 (d4237 v h) b314 b312 b316 b313
  have b590 : ¬ v 590 := u2x0 h.g36.c3197 b359
  have b593 : ¬ v 593 := u2x0 h.g37.c3230 b311
  have b65 : v 65 := u13x0 (d5335 v h) b593 b590 b302 b350 b304 b352 (neg2 b74) b29 b349 b301 b508 (neg2 b78)
  have b57 : v 57 := u2x0 h.g7.c596 (neg2 b65)
  have b75 : v 75 := u2x0 h.g13.c1148 (neg2 b65)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b227 : v 227 := u9x0 (d5332 v h) (neg2 b75) b229 (neg2 b81) (neg2 b136) (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b38 : v 38 := u2x1 h.g12.c1105 (neg2 b227)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  exact u4x4 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34) (neg2 b38)

theorem d5337 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ v 477 ∨ v 26 ∨ v 29 ∨ v 37 ∨ v 35 ∨ ¬ v 136 ∨ v 14 ∨ ¬ v 13 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b585 : v 585 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b311 : v 311 := u2x1 h.g36.c3147 (neg2 b585)
  have b299 : ¬ v 299 := u3x1 h.g36.c3152 (neg2 b585) b37
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b438 : v 438 := u5x4 h.g25.c2263 b14 b435 b436 b437
  have b329 : v 329 := u2x1 h.g25.c2260 (neg2 b438)
  have b55 : v 55 := u2x1 h.g25.c2262 (neg2 b438)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b51 : ¬ v 51 := u4x2 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b55)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b520 : v 520 := u5x2 h.g30.c2608 b35 b519 b521 b522
  exact u2x2 h.g30.c2600 (neg2 b520) b63

theorem d5338 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 29 ∨ v 37 ∨ ¬ v 81 ∨ v 35 ∨ ¬ v 281 ∨ v 241 ∨ v 242 ∨ ¬ v 136 ∨ v 214 ∨ v 14 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b583 : ¬ v 583 := u2x0 h.g35.c3125 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b102 : ¬ v 102 := u19x0 (d5336 v h) b211 b206 (neg2 b74) b581 b31 b209 b29 b37 (neg2 b81) b361 b313 (neg2 b136) b214 (neg2 b13) b7 (neg2 b8) (neg2 b3) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b585 : ¬ v 585 := u10x0 (d5337 v h) b477 b26 b29 b37 b35 (neg2 b136) b14 (neg2 b13) (neg2 b5)
  have b586 : v 586 := u5x4 h.g35.c3122 (neg2 b95) b583 b584 b585
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b347 : ¬ v 347 := u3x1 h.g36.c3160 (neg2 b586) b37
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b478 : ¬ v 478 := u3x0 h.g28.c2448 (neg2 b359) b31
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b521 : ¬ v 521 := u2x0 h.g30.c2604 b43
  exact u5x5 h.g30.c2608 b35 b519 b520 b521 b522

theorem d5339 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 580 ∨ v 452 ∨ v 444 ∨ v 340 ∨ v 292 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 27 ∨ ¬ v 281 ∨ v 289 ∨ v 337 ∨ ¬ v 136 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b452 : ¬ v 452 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b19 : v 19 := u12x0 (d5256 v h) b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  exact u5x5 h.g26.c2345 b18 b451 b452 b453 b454

theorem d5340 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 37 ∨ ¬ v 81 ∨ v 35 ∨ ¬ v 281 ∨ v 171 ∨ v 289 ∨ v 337 ∨ ¬ v 136 ∨ ¬ v 40 ∨ v 214 ∨ v 14 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b27 : ¬ v 27 := u17x0 (d5338 v h) b29 b37 (neg2 b81) b35 (neg2 b281) b241 b242 (neg2 b136) b214 b14 (neg2 b13) b7 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b75 : ¬ v 75 := u9x1 (d5332 v h) b227 b229 (neg2 b81) (neg2 b136) (neg2 b13) (neg2 b8) (neg2 b3) (neg2 b2)
  have b61 : ¬ v 61 := u2x1 h.g13.c1144 b75
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b65 : ¬ v 65 := u2x1 h.g13.c1148 b75
  have b260 : ¬ v 260 := u2x0 h.g14.c1237 b75
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b26 : v 26 := u15x0 (d5339 v h) b580 b452 b444 b340 b292 (neg2 b94) (neg2 b86) b27 (neg2 b281) b289 b337 (neg2 b136) (neg2 b5) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b32 : ¬ v 32 := u4x1 h.g5.c433 (neg2 b26) (neg2 b34) (neg2 b40)
  have b359 : ¬ v 359 := u8x0 (d5120 v h) b31 b29 b39 b475 b531 b532 b476
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b261 : v 261 := u6x2 h.g14.c1250 b29 b260 b262 b263 b264
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b80 : ¬ v 80 := u2x1 h.g14.c1240 (neg2 b261)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b509 : ¬ v 509 := u3x0 h.g29.c2566 (neg2 b311) b39
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b312 : ¬ v 312 := u3x0 h.g18.c1572 (neg2 b74) b31
  have b360 : ¬ v 360 := u3x0 h.g22.c1944 (neg2 b74) b31
  exact u27x27 (d5325 v h) b444 b316 b364 b312 b360 b339 b291 (neg2 b94) (neg2 b86) b340 b292 b29 b509 b336 b288 b35 (neg2 b281) b361 b313 b289 b337 b579 b507 b443 (neg2 b13) (neg2 b5) (neg2 b2)

theorem d5341 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 136 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b281 : v 281 := u9x0 (d5264 v h) b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b40 : v 40 := u8x0 (d5309 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b15 : ¬ v 15 := u8x0 (d5208 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b81 : v 81 := u10x0 (d5331 v h) b35 (neg2 b136) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b29 : v 29 := u18x0 (d5340 v h) b37 (neg2 b81) b35 (neg2 b281) b171 b289 b337 (neg2 b136) (neg2 b40) b214 b14 (neg2 b13) b7 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b68 : v 68 := u4x3 (d5136 v h) (neg2 b136) b26 b25
  have b80 : ¬ v 80 := u3x1 h.g7.c618 (neg2 b68) b25
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b312 : ¬ v 312 := u3x0 h.g18.c1572 (neg2 b74) b31
  have b360 : ¬ v 360 := u3x0 h.g22.c1944 (neg2 b74) b31
  have b173 : ¬ v 173 := u16x0 (d5329 v h) b360 b312 b185 b211 b609 b477 b31 b28 b27 b361 b313 b607 b475 b214 b7
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b102 : ¬ v 102 := u29x0 (d5330 v h) (neg2 b172) b211 b206 b609 b477 b581 b28 b27 b336 b288 b35 b453 b459 b451 b171 b289 b337 b607 b579 b475 b443 b205 b170 b214 b7 (neg2 b9) (neg2 b5) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b209 : ¬ v 209 := u2x0 h.g42.c3937 (neg2 b243)
  have b208 : ¬ v 208 := u3x0 h.g12.c1047 (neg2 b95) b36
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d5342 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 102 ∨ v 509 ∨ v 613 ∨ v 39 ∨ v 37 ∨ v 611 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b613 : ¬ v 613 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2558 (neg2 b65) b39
  have b612 : ¬ v 612 := u3x0 h.g39.c3443 (neg2 b65) b39
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d5343 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 29 ∨ v 39 ∨ v 37 ∨ v 34 ∨ v 283 ∨ v 331 ∨ ¬ v 136 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b330 : ¬ v 330 := u3x0 h.g19.c1719 (neg2 b75) b34
  have b282 : ¬ v 282 := u3x0 h.g15.c1347 (neg2 b75) b34
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b312 : ¬ v 312 := u3x0 h.g18.c1573 (neg2 b75) b39
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b281 : v 281 := u9x0 (d5264 v h) b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b613 : ¬ v 613 := u3x0 h.g39.c3446 (neg2 b281) b34
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b65 : ¬ v 65 := u8x0 (d5342 v h) (neg2 b102) b509 b613 b39 b37 b611 b507
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b27 : ¬ v 27 := u18x0 (d5294 v h) b588 b364 (neg2 b102) b29 (neg2 b281) b361 b283 b331 (neg2 b136) b360 b81 b34 (neg2 b13) b6 (neg2 b9) (neg2 b5) (neg2 b2)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b23 : v 23 := u11x0 (d5087 v h) b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b26 : v 26 := u21x3 (d5238 v h) (neg2 b94) b580 (neg2 b86) b316 b364 b360 b312 b286 b334 b361 b313 b283 b331 b579 b412 b411 b330 b282 (neg2 b13) (neg2 b2)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b21 : ¬ v 21 := u4x2 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b444 : ¬ v 444 := u11x0 (d5242 v h) b31 (neg2 b94) b27 b39 (neg2 b78) b34 b29 b21 (neg2 b13) (neg2 b2)
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : ¬ v 311 := u3x1 h.g24.c2188 (neg2 b413) b14
  exact u2x2 h.g35.c3106 (neg2 b581) b311

theorem d5344 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 39 ∨ v 37 ∨ v 34 ∨ v 283 ∨ v 331 ∨ ¬ v 136 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b102 : ¬ v 102 := u14x0 (d5343 v h) b29 b39 b37 b34 b283 b331 (neg2 b136) b14 (neg2 b13) b6 (neg2 b9) (neg2 b5) (neg2 b2)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b173 : ¬ v 173 := u4x3 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b27 : v 27 := u4x3 (d4957 v h) (neg2 b207) b170 b171
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b260 : v 260 := u6x1 h.g14.c1250 b29 b261 b262 b263 b264
  exact u2x2 h.g14.c1238 (neg2 b260) (neg2 b74)

theorem d5345 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 172 ∨ v 336 ∨ v 288 ∨ v 211 ∨ v 206 ∨ v 609 ∨ v 477 ∨ v 581 ∨ v 28 ∨ v 27 ∨ v 453 ∨ v 459 ∨ v 451 ∨ v 171 ∨ v 289 ∨ v 337 ∨ v 607 ∨ v 579 ∨ v 475 ∨ v 443 ∨ v 205 ∨ v 170 ∨ v 214 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b609 : ¬ v 609 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b453 : ¬ v 453 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b459 : ¬ v 459 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b451 : ¬ v 451 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  exact u29x29 (d5316 v h) (neg2 b172) b340 b292 b211 b206 b609 b477 b581 b28 b27 b336 b288 b453 b459 b451 b171 b289 b337 b607 b579 b475 b443 b205 b170 b214 b7 (neg2 b9) (neg2 b5) (neg2 b2)

theorem d5347 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 444 ∨ v 477 ∨ v 31 ∨ v 27 ∨ v 509 ∨ v 39 ∨ v 34 ∨ v 507 ∨ v 475 ∨ v 443 ∨ v 412 ∨ v 411 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b508 : ¬ v 508 := u3x0 h.g29.c2558 (neg2 b65) b39
  have b476 : ¬ v 476 := u3x0 h.g28.c2432 (neg2 b65) b31
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b329 : ¬ v 329 := u3x1 h.g29.c2570 (neg2 b510) b34
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d5348 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u8x0 (d5208 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b281 : v 281 := u9x0 (d5264 v h) b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b35 : v 35 := u9x0 (d5341 v h) (neg2 b136) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b312 : ¬ v 312 := u3x0 h.g18.c1573 (neg2 b75) b39
  have b360 : ¬ v 360 := u3x0 h.g22.c1945 (neg2 b75) b39
  have b29 : v 29 := u13x0 (d5344 v h) b39 b37 b34 b283 b331 (neg2 b136) b14 (neg2 b13) b6 (neg2 b9) (neg2 b5) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b68 : v 68 := u4x3 (d5136 v h) (neg2 b136) b26 b25
  have b80 : ¬ v 80 := u3x1 h.g7.c618 (neg2 b68) b25
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b288 : ¬ v 288 := u3x0 h.g16.c1391 (neg2 b74) b27
  have b336 : ¬ v 336 := u3x0 h.g20.c1763 (neg2 b74) b27
  have b173 : ¬ v 173 := u16x0 (d5329 v h) b360 b312 b185 b211 b609 b477 b31 b28 b27 b361 b313 b607 b475 b214 b7
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b101 : ¬ v 101 := u28x0 (d5345 v h) (neg2 b172) b336 b288 b211 b206 b609 b477 b581 b28 b27 b453 b459 b451 b171 b289 b337 b607 b579 b475 b443 b205 b170 b214 b7 (neg2 b9) (neg2 b5) (neg2 b2)
  have b209 : ¬ v 209 := u2x0 h.g12.c1050 b101
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b61 : ¬ v 61 := u8x0 (d5275 v h) b477 b581 (neg2 b94) b579 b475 b28 b27
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b65 : ¬ v 65 := u14x0 (d5347 v h) b444 b477 b31 b27 b509 b39 b34 b507 b475 b443 b412 b411 b6
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d5349 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 281 ∨ ¬ v 78 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  exact u9x9 (d5264 v h) b281 b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)

theorem d5350 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 209 ∨ v 170 ∨ ¬ v 78 ∨ v 31 ∨ v 26 ∨ v 136 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b60 : v 60 := u7x0 (d5349 v h) b281 (neg2 b78) b14 (neg2 b13) b6 (neg2 b5)
  have b135 : ¬ v 135 := u2x0 h.g8.c739 (neg2 b60)
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b208 : v 208 := u4x2 (d4161 v h) (neg2 b173) b209 b205
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b581 : ¬ v 581 := u2x0 h.g35.c3106 b311
  exact u5x5 h.g35.c3081 (neg2 b94) b579 b580 b581 b582

theorem d5351 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 94 ∨ v 581 ∨ ¬ v 78 ∨ v 31 ∨ v 39 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b359 : ¬ v 359 := u8x0 (d5120 v h) b31 b29 b39 b475 b531 b532 b476
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d5352 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 581 ∨ v 545 ∨ v 170 ∨ v 241 ∨ ¬ v 78 ∨ v 31 ∨ v 39 ∨ v 29 ∨ v 136 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inl z))
  have b545 : ¬ v 545 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b135 : ¬ v 135 := u7x0 (d5351 v h) (neg2 b94) b581 (neg2 b78) b31 b39 b29
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d5354 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 208 ∨ v 209 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr z))
  have b205 : ¬ v 205 := u2x1 h.g41.c3845 (neg2 b173)
  exact u4x4 (d4161 v h) (neg2 b173) b209 b208 b205

theorem d5356 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 78 ∨ v 31 ∨ v 26 ∨ v 29 ∨ v 136 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b60 : v 60 := u7x0 (d5349 v h) b281 (neg2 b78) b14 (neg2 b13) b6 (neg2 b5)
  have b170 : ¬ v 170 := u2x0 h.g10.c877 (neg2 b60)
  have b240 : ¬ v 240 := u2x0 h.g13.c1153 (neg2 b60)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b209 : v 209 := u11x1 (d5350 v h) b281 b170 (neg2 b78) b31 b26 b136 b14 (neg2 b13) b6 (neg2 b5)
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5357 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 477 ∨ v 485 ∨ v 499 ∨ v 391 ∨ v 483 ∨ v 475 ∨ v 31 ∨ v 26 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b499 : ¬ v 499 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b500 : ¬ v 500 := u2x0 h.g28.c2507 b62
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b502 : ¬ v 502 := u2x0 h.g29.c2514 b55
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b501 : v 501 := u5x3 h.g29.c2515 b31 b499 b500 b502
  exact u2x2 h.g28.c2509 (neg2 b501) b293

theorem d5358 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 27 ∨ v 39 ∨ v 29 ∨ v 136 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b499 : ¬ v 499 := u2x0 h.g28.c2506 (neg2 b381)
  have b281 : v 281 := u10x0 (d5356 v h) (neg2 b78) b31 b26 b29 b136 b14 (neg2 b13) b6 (neg2 b5)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b545 : ¬ v 545 := u3x0 h.g31.c2729 (neg2 b281) b4
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b135 : ¬ v 135 := u12x0 (d5357 v h) b477 b485 b499 b391 b483 b475 b31 b26 (neg2 b13) b7 (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b94 : ¬ v 94 := u16x0 (d5352 v h) b581 b545 b170 b241 (neg2 b78) b31 b39 b29 b136 (neg2 b13) b4 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5)
  have b205 : ¬ v 205 := u2x1 h.g41.c3845 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d5359 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 281 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  exact u9x9 (d5264 v h) b281 b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)

theorem d5360 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 226 ∨ ¬ v 79 ∨ v 229 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 93 ∨ v 241 ∨ v 242 ∨ v 227 ∨ ¬ v 137 ∨ v 240 ∨ ¬ v 72 ∨ v 228 ∨ ¬ v 40 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b68 : ¬ v 68 := u3x0 h.g7.c617 (neg2 b79) b17
  have b611 : ¬ v 611 := u2x0 h.g38.c3423 (neg2 b79)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b225 : ¬ v 225 := u2x0 h.g12.c1100 (neg2 b75)
  have b36 : v 36 := u6x0 h.g12.c1112 b225 b226 b227 b228 b229
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b67 : ¬ v 67 := u3x0 h.g7.c611 (neg2 b75) b33
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b612 : v 612 := u14x10 (d4947 v h) (neg2 b93) b242 b368 b320 b241 b366 b318 b240 b319 b367 b611 b24 b21
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b255 : v 255 := u6x1 h.g14.c1236 b21 b256 b257 b258 b259
  exact u2x2 h.g14.c1224 (neg2 b255) (neg2 b73)

theorem d5361 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ v 227 ∨ v 281 ∨ ¬ v 72 ∨ v 31 ∨ v 39 ∨ v 29 ∨ v 136 ∨ ¬ v 40 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : ¬ v 171 := fun z => rejected (Or.inl z)
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b135 : ¬ v 135 := u6x0 (d5359 v h) b281 b14 (neg2 b13) b6 (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b170 : ¬ v 170 := u3x0 h.g10.c885 (neg2 b72) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b181 : v 181 := u8x5 (d4734 v h) (neg2 b10) b182 b180 (neg2 b13) b184 (neg2 b5) (neg2 b9)
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b80 : ¬ v 80 := u10x0 (d5219 v h) (neg2 b79) b362 b314 (neg2 b93) b31 b316 b364 b360 b312
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b75 : ¬ v 75 := u17x0 (d5360 v h) b226 (neg2 b79) b229 b21 (neg2 b20) (neg2 b93) b241 b242 b227 (neg2 b137) b240 (neg2 b72) b228 (neg2 b40) (neg2 b8) (neg2 b3)
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  exact u9x9 (d5264 v h) b281 b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)

theorem d5362 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 72 ∨ v 31 ∨ v 26 ∨ v 39 ∨ v 29 ∨ v 136 ∨ ¬ v 40 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b135 : ¬ v 135 := u6x0 (d5359 v h) b281 b14 (neg2 b13) b6 (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b171 : v 171 := u15x0 (d5361 v h) b227 b281 (neg2 b72) b31 b39 b29 b136 (neg2 b40) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3)
  exact u3x3 (d5020 v h) (neg2 b171) b135 b6

theorem d5363 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 477 ∨ v 485 ∨ v 31 ∨ v 26 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b499 : ¬ v 499 := u2x0 h.g28.c2506 (neg2 b381)
  exact u12x12 (d5357 v h) (neg2 b135) b477 b485 b499 b391 b483 b475 b31 b26 (neg2 b13) b7 (neg2 b2)

theorem d5364 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ v 227 ∨ v 135 ∨ v 581 ∨ ¬ v 72 ∨ v 31 ∨ v 39 ∨ v 29 ∨ v 136 ∨ ¬ v 40 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : ¬ v 171 := fun z => rejected (Or.inl z)
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b170 : ¬ v 170 := u3x0 h.g10.c885 (neg2 b72) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b205 : ¬ v 205 := u2x1 h.g41.c3845 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b208 : v 208 := u4x2 (d4161 v h) (neg2 b173) b209 b205
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b181 : v 181 := u8x5 (d4734 v h) (neg2 b10) b182 b180 (neg2 b13) b184 (neg2 b5) (neg2 b9)
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b579 : ¬ v 579 := u2x0 h.g35.c3085 (neg2 b79)
  have b80 : ¬ v 80 := u10x0 (d5219 v h) (neg2 b79) b362 b314 (neg2 b93) b31 b316 b364 b360 b312
  have b226 : ¬ v 226 := u2x0 h.g12.c1101 b80
  have b75 : ¬ v 75 := u17x0 (d5360 v h) b226 (neg2 b79) b229 b21 (neg2 b20) (neg2 b93) b241 b242 b227 (neg2 b137) b240 (neg2 b72) b228 (neg2 b40) (neg2 b8) (neg2 b3)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b65 : ¬ v 65 := u2x1 h.g13.c1148 b75
  have b361 : ¬ v 361 := u3x0 h.g22.c1953 (neg2 b81) b39
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b359 : ¬ v 359 := u5x1 (d4240 v h) b362 b364 b361 b360
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d5365 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 39 ∨ v 29 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b136 : ¬ v 136 := u8x0 (d5348 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b40 : v 40 := u8x0 (d5309 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b78 : ¬ v 78 := u11x0 (d5358 v h) (neg2 b27) b39 b29 b136 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b281 : v 281 := u14x0 (d5362 v h) (neg2 b72) b31 b26 b39 b29 b136 (neg2 b40) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b135 : ¬ v 135 := u8x0 (d5363 v h) b477 b485 b31 b26 (neg2 b13) b7 (neg2 b2)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b171 : v 171 := u16x0 (d5364 v h) b227 b135 b581 (neg2 b72) b31 b39 b29 b136 (neg2 b40) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3)
  exact u3x3 (d5020 v h) (neg2 b171) b135 b6

theorem d5368 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 171 ∨ v 27 ∨ v 29 ∨ v 136 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5370 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 292 ∨ ¬ v 94 ∨ ¬ v 172 ∨ ¬ v 281 ∨ v 288 ∨ v 21 ∨ ¬ v 135 ∨ v 27 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b579 : ¬ v 579 := u3x0 h.g35.c3092 (neg2 b377) b27
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1399 (neg2 b80) b27
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b461 : ¬ v 461 := u8x0 (d5258 v h) b291 (neg2 b172) b292 b289 b288 (neg2 b9) (neg2 b5)
  exact u5x5 h.g27.c2367 b21 b459 b460 b461 b462

theorem d5371 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 34 ∨ v 35 ∨ v 29 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : ¬ v 171 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b27 : ¬ v 27 := u10x0 (d5365 v h) b39 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b136 : ¬ v 136 := u8x0 (d5348 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b135 : v 135 := u6x0 (d5368 v h) b171 b27 b29 b136 b6
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b66 : ¬ v 66 := u2x1 h.g8.c745 (neg2 b135)
  have b70 : ¬ v 70 := u2x0 h.g40.c3565 (neg2 b135)
  have b71 : ¬ v 71 := u2x0 h.g40.c3574 (neg2 b135)
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b21 : ¬ v 21 := u6x0 (d5214 v h) (neg2 b135) b7 (neg2 b10) (neg2 b8) (neg2 b3)
  have b170 : ¬ v 170 := u3x0 h.g10.c885 (neg2 b72) b6
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b532 : ¬ v 532 := u2x0 h.g30.c2633 b63
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  have b241 : ¬ v 241 := u3x0 (d4976 v h) b170 b21
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b205 : ¬ v 205 := u3x0 h.g11.c1022 (neg2 b57) b7
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b281 : v 281 := u6x1 (d5359 v h) (neg2 b135) b14 (neg2 b13) b6 (neg2 b5)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b611 : ¬ v 611 := u3x0 h.g39.c3430 (neg2 b377) b35
  have b475 : ¬ v 475 := u3x0 h.g27.c2420 (neg2 b377) b27
  have b579 : ¬ v 579 := u3x0 h.g35.c3092 (neg2 b377) b27
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b26 : v 26 := u11x0 (d5370 v h) b292 (neg2 b94) (neg2 b172) (neg2 b281) b288 b21 (neg2 b135) b27 (neg2 b9) (neg2 b5)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b359 : ¬ v 359 := u8x0 (d5120 v h) b31 b29 b39 b475 b531 b532 b476
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b533 : ¬ v 533 := u2x0 h.g30.c2636 (neg2 b311)
  have b613 : ¬ v 613 := u3x0 h.g39.c3451 (neg2 b311) b39
  have b534 : v 534 := u5x4 h.g30.c2641 b39 b531 b532 b533
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b347 : v 347 := u2x1 h.g30.c2638 (neg2 b534)
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d5372 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 35 ∨ v 29 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b27 : ¬ v 27 := u10x0 (d5365 v h) b39 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b171 : v 171 := u11x0 (d5371 v h) (neg2 b34) b35 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b70 : ¬ v 70 := u2x0 h.g40.c3606 (neg2 b171)
  have b71 : ¬ v 71 := u2x0 h.g40.c3615 (neg2 b171)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b135 : v 135 := u3x1 (d5020 v h) (neg2 b171) b6
  have b80 : ¬ v 80 := u3x1 h.g10.c894 (neg2 b171) b27
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b67 : v 67 := u4x1 (d4999 v h) (neg2 b135) b71 b70
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b33 : v 33 := u3x2 h.g7.c611 (neg2 b67) (neg2 b75)
  have b26 : v 26 := u3x2 h.g8.c748 (neg2 b135) (neg2 b74)
  have b25 : v 25 := u3x2 h.g7.c610 (neg2 b67) (neg2 b74)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d5373 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 477 ∨ v 435 ∨ v 475 ∨ v 437 ∨ v 31 ∨ v 26 ∨ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b436 : ¬ v 436 := u2x0 h.g25.c2256 (neg2 b65)
  have b476 : ¬ v 476 := u3x0 h.g28.c2432 (neg2 b65) b31
  have b438 : v 438 := u5x4 h.g25.c2263 b14 b435 b436 b437
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b329 : v 329 := u2x1 h.g25.c2260 (neg2 b438)
  exact u3x3 h.g28.c2444 (neg2 b478) (neg2 b329) b26

theorem d5374 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 477 ∨ v 435 ∨ v 475 ∨ v 437 ∨ v 31 ∨ v 26 ∨ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b478 : ¬ v 478 := u3x0 h.g28.c2448 (neg2 b359) b31
  have b436 : v 436 := u5x2 h.g25.c2263 b14 b435 b437 b438
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b60 : v 60 := u2x1 h.g25.c2255 (neg2 b436)
  exact u3x3 h.g27.c2428 (neg2 b476) (neg2 b60) b26

theorem d5375 (v : Nat → Prop) (h : Inputs v) : v 436 ∨ v 435 ∨ v 419 ∨ v 334 ∨ v 333 ∨ v 332 ∨ v 330 ∨ v 281 ∨ v 14 ∨ ¬ v 13 ∨ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b436 : ¬ v 436 := fun z => rejected (Or.inl z)
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inl z))
  have b419 : ¬ v 419 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b420 : v 420 := u9x2 (d5264 v h) b281 b436 b435 b419 b14 (neg2 b13) b6 (neg2 b5)
  have b438 : v 438 := u5x4 h.g25.c2263 b14 b435 b436 b437
  have b60 : v 60 := u2x1 h.g25.c2211 (neg2 b420)
  have b329 : v 329 := u2x1 h.g25.c2260 (neg2 b438)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  exact u6x6 h.g19.c1705 (neg2 b329) b330 b331 b332 b333 b334

theorem d5376 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 476 ∨ v 516 ∨ ¬ v 79 ∨ v 21 ∨ ¬ v 93 ∨ v 437 ∨ v 31 ∨ v 26 ∨ v 34 ∨ v 29 ∨ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b516 : ¬ v 516 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b376 : v 376 := u2x0 h.g24.c2152 (neg2 b79)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b475 : ¬ v 475 := u2x0 h.g27.c2413 (neg2 b79)
  have b359 : ¬ v 359 := u8x0 (d5374 v h) b477 b435 b475 b437 b31 b26 b14
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b577 : v 577 := u4x2 (d4724 v h) (neg2 b79) (neg2 b93) b578
  have b299 : ¬ v 299 := u3x1 h.g35.c3070 (neg2 b577) b21
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b347 : v 347 := u2x1 h.g30.c2594 (neg2 b518)
  exact u3x3 h.g28.c2446 (neg2 b478) (neg2 b347) b29

theorem d5377 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 31 ∨ v 26 ∨ v 171 ∨ v 34 ∨ v 29 ∨ v 136 ∨ ¬ v 40 ∨ v 15 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b78 : ¬ v 78 := u10x1 (d5356 v h) b281 b31 b26 b29 b136 b14 (neg2 b13) b6 (neg2 b5)
  have b135 : ¬ v 135 := u6x0 (d5359 v h) b281 b14 (neg2 b13) b6 (neg2 b5)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3617 (neg2 b173)
  have b205 : ¬ v 205 := u2x1 h.g41.c3845 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b181 : v 181 := u6x1 (d5151 v h) b78 b135 b184 b183 b6
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b256 : ¬ v 256 := u2x0 h.g14.c1226 (neg2 b79)
  have b372 : ¬ v 372 := u2x0 h.g23.c2035 (neg2 b79)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b539 : ¬ v 539 := u2x0 h.g30.c2665 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b68 : ¬ v 68 := u3x0 h.g7.c617 (neg2 b79) b17
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b436 : v 436 := u12x0 (d5375 v h) b435 b419 b334 b333 b332 b330 b281 b14 (neg2 b13) b6 (neg2 b5)
  have b60 : v 60 := u2x1 h.g25.c2255 (neg2 b436)
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b283 : ¬ v 283 := u2x0 h.g15.c1350 (neg2 b60)
  have b331 : ¬ v 331 := u2x0 h.g19.c1722 (neg2 b60)
  have b516 : ¬ v 516 := u2x0 h.g29.c2590 (neg2 b60)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b412 : v 412 := u12x8 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b411 b330 b282
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  have b375 : ¬ v 375 := u4x2 h.g40.c3563 (neg2 b69) (neg2 b137) (neg2 b412)
  have b477 : v 477 := u12x0 (d5376 v h) b476 b516 (neg2 b79) b21 (neg2 b93) b437 b31 b26 b34 b29 b14
  have b374 : ¬ v 374 := u7x5 (d4709 v h) (neg2 b173) b138 b68 (neg2 b412) b136 b17
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b36 : ¬ v 36 := u4x2 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b40)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b614 : v 614 := u6x2 (d4167 v h) b36 b612 (neg2 b293) (neg2 b378) (neg2 b102)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u3x3 h.g31.c2701 (neg2 b542) (neg2 b365) b15

theorem d5378 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 286 ∨ v 285 ∨ ¬ v 94 ∨ ¬ v 85 ∨ v 581 ∨ ¬ v 281 ∨ v 14 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b545 : ¬ v 545 := u3x0 h.g31.c2729 (neg2 b281) b4
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b282 : v 282 := u6x1 h.g15.c1333 (neg2 b281) b283 b284 b285 b286
  have b359 : ¬ v 359 := u3x1 h.g31.c2741 (neg2 b546) b14
  have b65 : ¬ v 65 := u2x1 h.g15.c1341 (neg2 b282)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  exact u5x5 h.g35.c3081 (neg2 b94) b579 b580 b581 b582

theorem d5379 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 171 ∨ v 35 ∨ v 29 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : ¬ v 34 := u10x0 (d5372 v h) b35 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u8x0 (d5348 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b40 : v 40 := u8x0 (d5309 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b15 : ¬ v 15 := u8x0 (d5208 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b281 : v 281 := u16x0 (d5377 v h) b31 b26 b171 b34 b29 b136 (neg2 b40) b15 (neg2 b13) b4 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b135 : ¬ v 135 := u8x0 (d5363 v h) b477 b485 b31 b26 (neg2 b13) b7 (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b205 : ¬ v 205 := u2x1 h.g41.c3845 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b444 : ¬ v 444 := u7x0 (d4970 v h) b182 b184 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b78 : ¬ v 78 := u9x0 (d5378 v h) b286 b285 (neg2 b94) (neg2 b85) b581 (neg2 b281) b14 b4
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b181 : v 181 := u6x1 (d5151 v h) b78 b135 b184 b183 b6
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b336 : ¬ v 336 := u3x0 h.g20.c1761 (neg2 b72) b6
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b283 : v 283 := u6x2 h.g15.c1333 (neg2 b281) b282 b284 b285 b286
  have b443 : ¬ v 443 := u2x0 h.g26.c2287 (neg2 b79)
  have b18 : v 18 := u3x2 h.g15.c1353 (neg2 b283) (neg2 b79)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d5380 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ v 35 ∨ v 29 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b171 : ¬ v 171 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u10x0 (d5372 v h) b35 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u8x0 (d5348 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b27 : ¬ v 27 := u11x0 (d5379 v h) b171 b35 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : v 135 := u6x0 (d5368 v h) b171 b27 b29 b136 b6
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b21 : ¬ v 21 := u6x0 (d5214 v h) (neg2 b135) b7 (neg2 b10) (neg2 b8) (neg2 b3)
  have b281 : v 281 := u6x1 (d5359 v h) (neg2 b135) b14 (neg2 b13) b6 (neg2 b5)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b475 : ¬ v 475 := u3x0 h.g27.c2420 (neg2 b377) b27
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b478 : ¬ v 478 := u3x0 h.g28.c2446 (neg2 b347) b29
  have b461 : v 461 := u5x3 h.g27.c2367 b21 b459 b460 b462
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b287 : v 287 := u2x1 h.g27.c2361 (neg2 b461)
  exact u3x3 h.g28.c2437 (neg2 b477) (neg2 b287) b27

theorem d5381 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 29 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b34 : ¬ v 34 := u10x0 (d5372 v h) b35 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b171 : v 171 := u10x0 (d5380 v h) b35 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b81 : ¬ v 81 := u3x1 h.g10.c895 (neg2 b171) b35
  have b135 : v 135 := u3x1 (d5020 v h) (neg2 b171) b6
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  exact u3x3 h.g8.c749 (neg2 b135) (neg2 b75) b34

theorem d5382 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ v 27 ∨ v 29 ∨ v 136 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  exact u6x6 (d5368 v h) b135 b171 b27 b29 b136 b6

theorem d5383 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b136 : ¬ v 136 := u8x0 (d5348 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b35 : v 35 := u9x0 (d5381 v h) b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b27 : ¬ v 27 := u10x0 (d5365 v h) b39 b29 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : v 135 := u5x0 (d5382 v h) b27 b29 b136 b6
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b459 : ¬ v 459 := u2x0 h.g27.c2358 (neg2 b379)
  have b531 : ¬ v 531 := u2x0 h.g30.c2632 (neg2 b381)
  exact u16x16 (d5307 v h) (neg2 b135) b531 b459 b419 b515 b508 b507 (neg2 b35) (neg2 b13) b6 b7 (neg2 b10) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5384 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 184 ∨ v 182 ∨ v 281 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b60 : v 60 := u7x0 (d5349 v h) b281 (neg2 b78) b14 (neg2 b13) b6 (neg2 b5)
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  exact u2x2 h.g10.c934 (neg2 b180) (neg2 b72)

theorem d5385 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 31 ∨ v 26 ∨ v 27 ∨ v 136 ∨ ¬ v 40 ∨ v 214 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b135 : ¬ v 135 := u6x0 (d5359 v h) b281 b14 (neg2 b13) b6 (neg2 b5)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b78 : ¬ v 78 := u8x0 (d5384 v h) b184 b182 b281 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b5)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b181 : v 181 := u6x1 (d5151 v h) b78 b135 b184 b183 b6
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b377 : v 377 := u2x0 h.g26.c2278 (neg2 b79)
  have b381 : v 381 := u2x0 h.g33.c2953 (neg2 b79)
  have b80 : ¬ v 80 := u10x0 (d5219 v h) (neg2 b79) b362 b314 (neg2 b93) b31 b316 b364 b360 b312
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b210 : v 210 := u6x1 h.g12.c1070 b7 b211 b212 b213 b214
  have b57 : ¬ v 57 := u2x1 h.g12.c1058 (neg2 b210)
  have b60 : ¬ v 60 := u2x1 h.g7.c591 b57
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  exact u9x9 (d5264 v h) b281 b436 b420 b435 b419 b14 (neg2 b13) b6 (neg2 b5)

theorem d5386 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 16 ∨ ¬ v 101 ∨ ¬ v 85 ∨ v 545 ∨ v 26 ∨ ¬ v 13 ∨ v 4 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b545 : ¬ v 545 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b180 : v 180 := u8x2 (d4734 v h) (neg2 b10) b182 (neg2 b13) b184 b181 (neg2 b5) (neg2 b9)
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b72 : ¬ v 72 := u2x1 h.g10.c934 (neg2 b180)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b365 : ¬ v 365 := u3x1 h.g31.c2742 (neg2 b546) b16
  have b66 : ¬ v 66 := u2x1 h.g8.c735 b72
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  exact u6x6 (d4425 v h) (neg2 b78) b26 b608 b414 b610 (neg2 b101)

theorem d5387 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b15 : ¬ v 15 := u8x0 (d5208 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b40 : v 40 := u8x0 (d5309 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u8x0 (d5348 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b29 : v 29 := u8x0 (d5383 v h) (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b281 : v 281 := u12x0 (d5385 v h) b31 b26 b27 b136 (neg2 b40) b214 (neg2 b13) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b545 : ¬ v 545 := u3x0 h.g31.c2729 (neg2 b281) b4
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b135 : ¬ v 135 := u8x0 (d5363 v h) b477 b485 b31 b26 (neg2 b13) b7 (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b16 : ¬ v 16 := u4x1 h.g3.c246 (neg2 b8) (neg2 b36) (neg2 b40)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b78 : ¬ v 78 := u11x0 (d5386 v h) b16 (neg2 b101) (neg2 b85) b545 b26 (neg2 b13) b4 (neg2 b10) (neg2 b9) (neg2 b5)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b181 : v 181 := u6x1 (d5151 v h) b78 b135 b184 b183 b6
  have b312 : ¬ v 312 := u3x0 h.g18.c1570 (neg2 b72) b14
  have b360 : ¬ v 360 := u3x0 h.g22.c1942 (neg2 b72) b14
  have b79 : v 79 := u2x1 h.g10.c935 (neg2 b181)
  have b543 : ¬ v 543 := u2x0 h.g31.c2706 (neg2 b79)
  have b607 : ¬ v 607 := u2x0 h.g38.c3382 (neg2 b79)
  have b80 : ¬ v 80 := u10x0 (d5219 v h) (neg2 b79) b362 b314 (neg2 b93) b31 b316 b364 b360 b312
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b210 : v 210 := u6x1 h.g12.c1070 b7 b211 b212 b213 b214
  have b57 : ¬ v 57 := u2x1 h.g12.c1058 (neg2 b210)
  have b64 : ¬ v 64 := u2x1 h.g7.c595 b57
  have b66 : ¬ v 66 := u2x1 h.g7.c597 b57
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : ¬ v 365 := u3x1 h.g31.c2742 (neg2 b546) b16
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d5390 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 62 ∨ v 21 ∨ v 183 ∨ v 211 ∨ v 181 ∨ v 29 ∨ v 213 ∨ v 6 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b182 : v 182 := u6x3 h.g11.c946 b6 b180 b181 b183 b184
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d5394 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 494 ∨ v 486 ∨ v 491 ∨ v 483 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inl z))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b491 : ¬ v 491 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b493 : v 493 := u5x3 h.g28.c2493 b29 b491 b492 b494
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  exact u4x4 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42) (neg2 b45)

theorem d5396 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 51 ∨ v 431 ∨ v 432 ∨ v 433 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b431 : ¬ v 431 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b432 : ¬ v 432 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b434 : v 434 := u5x4 h.g25.c2252 b12 b431 b432 b433
  exact u2x2 h.g25.c2251 (neg2 b434) b54

theorem d5397 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 281 ∨ v 26 ∨ v 29 ∨ v 213 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b380 : v 380 := u2x0 h.g30.c2655 (neg2 b78)
  have b382 : v 382 := u2x0 h.g37.c3249 (neg2 b78)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b440 : ¬ v 440 := u2x0 h.g25.c2266 b60
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b439 : ¬ v 439 := u2x0 h.g25.c2265 (neg2 b382)
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b62 : v 62 := u9x0 (d5394 v h) b494 b486 b491 b483 b26 b29 (neg2 b9) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b11 : ¬ v 11 := u8x0 (d5396 v h) (neg2 b51) b431 b432 b433 (neg2 b10) (neg2 b9) (neg2 b5)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b442 : v 442 := u5x4 h.g26.c2274 b16 b439 b440 b441
  exact u2x2 h.g26.c2273 (neg2 b442) b56

theorem d5400 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b72 : ¬ v 72 := u3x1 h.g10.c885 (neg2 b170) b6
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  exact u2x2 h.g8.c737 (neg2 b135) b72

theorem d5401 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 222 ∨ ¬ v 244 ∨ v 31 ∨ v 183 ∨ v 477 ∨ v 581 ∨ v 485 ∨ v 221 ∨ v 211 ∨ v 26 ∨ ¬ v 78 ∨ v 29 ∨ v 213 ∨ v 6 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b484 : v 484 := u5x2 h.g28.c2471 b26 b483 b485 b486
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b62 : v 62 := u2x1 h.g28.c2463 (neg2 b484)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b21 : v 21 := u12x2 (d5390 v h) (neg2 b244) (neg2 b62) b183 b211 b181 b29 b213 b6 b7 (neg2 b10) (neg2 b9)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  exact u2x2 h.g12.c1092 (neg2 b223) b94

theorem d5402 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 286 ∨ v 301 ∨ ¬ v 86 ∨ v 304 ∨ ¬ v 244 ∨ v 35 ∨ v 183 ∨ v 282 ∨ v 300 ∨ v 211 ∨ ¬ v 281 ∨ v 26 ∨ ¬ v 78 ∨ v 29 ∨ v 213 ∨ v 6 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b284 : v 284 := u6x3 h.g15.c1333 (neg2 b281) b282 b283 b285 b286
  have b87 : ¬ v 87 := u3x1 h.g15.c1361 (neg2 b284) b26
  have b18 : v 18 := u3x2 h.g15.c1360 (neg2 b284) (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b210 : v 210 := u6x1 h.g12.c1070 b7 b211 b212 b213 b214
  have b62 : ¬ v 62 := u12x1 (d5390 v h) (neg2 b244) b21 b183 b211 b181 b29 b213 b6 b7 (neg2 b10) (neg2 b9)
  have b302 : ¬ v 302 := u3x0 h.g17.c1495 (neg2 b86) b21
  have b57 : ¬ v 57 := u2x1 h.g12.c1058 (neg2 b210)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b299 : ¬ v 299 := u6x0 h.g17.c1468 b300 b301 b302 b303 b304
  have b63 : ¬ v 63 := u2x1 h.g7.c594 b57
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b522 : v 522 := u5x4 h.g30.c2608 b35 b519 b520 b521
  exact u2x2 h.g30.c2605 (neg2 b522) b347

theorem d5403 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 304 ∨ ¬ v 244 ∨ v 35 ∨ v 31 ∨ v 183 ∨ v 26 ∨ ¬ v 136 ∨ v 29 ∨ v 213 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b282 : ¬ v 282 := u3x0 h.g15.c1346 (neg2 b74) b26
  have b300 : ¬ v 300 := u3x0 h.g17.c1481 (neg2 b74) b29
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b281 : v 281 := u10x1 (d5397 v h) (neg2 b136) b26 b29 b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b329 : ¬ v 329 := u18x0 (d5401 v h) b222 (neg2 b244) b31 b183 b477 b581 b485 b221 b211 b26 (neg2 b78) b29 b213 b6 (neg2 b10) (neg2 b9) (neg2 b8)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b82 : ¬ v 82 := u3x1 h.g8.c758 (neg2 b136) b42
  have b493 : ¬ v 493 := u2x0 h.g28.c2489 b45
  have b103 : ¬ v 103 := u3x1 h.g13.c1193 (neg2 b244) b45
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b94 : ¬ v 94 := u21x0 (d5402 v h) b286 b301 (neg2 b86) b304 (neg2 b244) b35 b183 b282 b300 b211 (neg2 b281) b26 (neg2 b78) b29 b213 b6 b7 (neg2 b10) (neg2 b9) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b20 : v 20 := u3x2 h.g12.c1039 (neg2 b207) (neg2 b86)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b62 : ¬ v 62 := u12x1 (d5390 v h) (neg2 b244) b21 b183 b211 b181 b29 b213 b6 b7 (neg2 b10) (neg2 b9)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b494 : v 494 := u5x4 h.g28.c2493 b29 b491 b492 b493
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  exact u4x4 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50) (neg2 b53)

theorem d5404 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 34 ∨ v 31 ∨ v 183 ∨ v 26 ∨ ¬ v 136 ∨ v 29 ∨ v 213 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b281 : v 281 := u10x1 (d5397 v h) (neg2 b136) b26 b29 b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b86 : ¬ v 86 := u15x0 (d5403 v h) b304 (neg2 b244) b35 b31 b183 b26 (neg2 b136) b29 b213 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b208 : v 208 := u4x2 (d4161 v h) (neg2 b173) b209 b205
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b62 : ¬ v 62 := u12x1 (d5390 v h) (neg2 b244) b21 b183 b211 b181 b29 b213 b6 b7 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b180 : v 180 := u6x1 h.g11.c946 b6 b181 b182 b183 b184
  have b359 : ¬ v 359 := u3x1 h.g28.c2448 (neg2 b478) b31
  have b72 : ¬ v 72 := u2x1 h.g10.c934 (neg2 b180)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b65 : ¬ v 65 := u2x1 h.g8.c734 b72
  have b580 : v 580 := u5x2 h.g35.c3081 (neg2 b94) b579 b581 b582
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d5405 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 392 ∨ v 477 ∨ v 485 ∨ v 26 ∨ ¬ v 78 ∨ v 29 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b493 : v 493 := u5x3 h.g28.c2493 b29 b491 b492 b494
  exact u2x2 h.g28.c2487 (neg2 b493) b293

theorem d5406 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 191 ∨ v 190 ∨ v 210 ∨ ¬ v 72 ∨ ¬ v 87 ∨ v 262 ∨ ¬ v 95 ∨ ¬ v 34 ∨ v 263 ∨ v 260 ∨ v 211 ∨ ¬ v 27 ∨ v 29 ∨ v 213 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inl z))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b260 : ¬ v 260 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b192 : v 192 := u6x3 h.g11.c974 b35 b190 b191 b193 b194
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b214 : v 214 := u6x5 h.g12.c1070 b7 b210 b211 b212 b213
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  have b261 : v 261 := u6x2 h.g14.c1250 b29 b260 b262 b263 b264
  have b368 : ¬ v 368 := u3x0 h.g22.c2005 (neg2 b87) b32
  have b320 : ¬ v 320 := u3x0 h.g18.c1633 (neg2 b87) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b81 : v 81 := u2x1 h.g14.c1239 (neg2 b261)
  exact u9x9 (d4979 v h) (neg2 b72) (neg2 b102) b321 b369 b368 b320 b40 (neg2 b81) b16

theorem d5407 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 62 ∨ ¬ v 207 ∨ ¬ v 172 ∨ v 477 ∨ v 553 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b20 : v 20 := u3x2 h.g12.c1039 (neg2 b207) (neg2 b86)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b552 : v 552 := u5x2 h.g32.c2784 (neg2 b87) b551 b553 b554
  have b446 : ¬ v 446 := u4x2 h.g41.c3843 (neg2 b172) (neg2 b207) (neg2 b476)
  have b445 : ¬ v 445 := u4x2 h.g41.c3842 (neg2 b172) (neg2 b207) (neg2 b476)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  have b28 : v 28 := u3x2 h.g32.c2805 (neg2 b552) (neg2 b62)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  exact u4x4 h.g3.c328 (neg2 b20) (neg2 b22) (neg2 b28) (neg2 b30)

theorem d5408 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 31 ∨ v 14 ∨ ¬ v 27 ∨ ¬ v 136 ∨ v 29 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b360 : ¬ v 360 := u3x0 h.g22.c1944 (neg2 b74) b31
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b282 : ¬ v 282 := u3x0 h.g15.c1346 (neg2 b74) b26
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b281 : v 281 := u10x1 (d5397 v h) (neg2 b136) b26 b29 b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b583 : ¬ v 583 := u2x0 h.g35.c3125 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b69 : ¬ v 69 := u2x0 h.g40.c3558 (neg2 b136)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b244 : ¬ v 244 := u13x0 (d5404 v h) (neg2 b34) b31 b183 b26 (neg2 b136) b29 b213 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b172 : v 172 := u5x1 (d4230 v h) (neg2 b243) b35 b170 b171
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b59 : ¬ v 59 := u3x0 (d4104 v h) b69 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b20 : v 20 := u3x2 h.g12.c1039 (neg2 b207) (neg2 b86)
  have b284 : ¬ v 284 := u3x0 h.g15.c1361 (neg2 b87) b26
  have b362 : ¬ v 362 := u3x0 h.g22.c1959 (neg2 b87) b31
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b278 : ¬ v 278 := u3x0 h.g15.c1315 (neg2 b86) b17
  have b62 : v 62 := u10x0 (d5405 v h) b392 b477 b485 b26 (neg2 b78) b29 b7 (neg2 b9) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b102 : ¬ v 102 := u20x0 (d5406 v h) b191 b190 b210 (neg2 b72) (neg2 b87) b262 (neg2 b95) (neg2 b34) b263 b260 b211 (neg2 b27) b29 b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b261 : v 261 := u6x2 h.g14.c1250 b29 b260 b262 b263 b264
  have b81 : v 81 := u2x1 h.g14.c1239 (neg2 b261)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b329 : ¬ v 329 := u8x0 (d5407 v h) (neg2 b62) (neg2 b207) (neg2 b172) b477 b553 b26 (neg2 b78)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b311 : ¬ v 311 := u3x1 h.g24.c2188 (neg2 b413) b14
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b585 : ¬ v 585 := u2x0 h.g36.c3147 b311
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b586 : v 586 := u5x4 h.g35.c3122 (neg2 b95) b583 b584 b585
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b96 : ¬ v 96 := u3x1 h.g13.c1186 (neg2 b243) b45
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b364 : v 364 := u5x2 (d4240 v h) b362 (neg2 b359) b361 b360
  have b280 : v 280 := u6x5 h.g14.c1288 (neg2 b275) b276 b277 b278 b279
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b49 : v 49 := u3x2 h.g15.c1332 (neg2 b280) (neg2 b104)
  have b50 : v 50 := u3x2 h.g15.c1377 (neg2 b286) (neg2 b104)
  exact u4x4 h.g6.c533 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d5409 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  exact u3x3 (d5167 v h) (neg2 b136) b67 b68

theorem d5410 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 62 ∨ ¬ v 281 ∨ v 209 ∨ v 171 ∨ v 547 ∨ v 443 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b549 : ¬ v 549 := u3x0 h.g32.c2770 (neg2 b281) b18
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d5411 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 27 ∨ ¬ v 136 ∨ v 29 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b547 : ¬ v 547 := u2x0 h.g31.c2746 (neg2 b78)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b281 : v 281 := u10x1 (d5397 v h) (neg2 b136) b26 b29 b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b62 : v 62 := u10x0 (d5405 v h) b392 b477 b485 b26 (neg2 b78) b29 b7 (neg2 b9) (neg2 b2)
  have b21 : ¬ v 21 := u12x0 (d5410 v h) (neg2 b62) (neg2 b281) b209 b171 b547 b443 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b282 : ¬ v 282 := u3x0 h.g15.c1346 (neg2 b74) b26
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b244 : ¬ v 244 := u12x0 (d5390 v h) (neg2 b62) b21 b183 b211 b181 b29 b213 b6 b7 (neg2 b10) (neg2 b9)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b173 : ¬ v 173 := u4x3 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b329 : ¬ v 329 := u8x0 (d5407 v h) (neg2 b62) (neg2 b207) (neg2 b172) b477 b553 b26 (neg2 b78)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b284 : ¬ v 284 := u3x0 h.g15.c1361 (neg2 b87) b26
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b31 : ¬ v 31 := u4x1 h.g5.c465 (neg2 b27) (neg2 b43) (neg2 b47)
  have b96 : ¬ v 96 := u3x1 h.g13.c1186 (neg2 b243) b45
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b34 : ¬ v 34 := u12x0 (d5408 v h) b31 b14 (neg2 b27) (neg2 b136) b29 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b102 : ¬ v 102 := u3x1 h.g15.c1376 (neg2 b286) b34
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  exact u2x2 h.g14.c1247 (neg2 b264) b102

theorem d5412 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 192 ∨ v 35 ∨ ¬ v 93 ∨ v 224 ∨ ¬ v 102 ∨ ¬ v 14 ∨ v 325 ∨ v 277 ∨ v 190 ∨ v 220 ∨ ¬ v 68 ∨ v 324 ∨ v 276 ∨ v 221 ∨ ¬ v 136 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  exact u12x12 (d5232 v h) b17 b327 b279 b325 b277 b328 b280 b324 b276 b373 b372 (neg2 b86)

theorem d5413 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 284 ∨ v 199 ∨ ¬ v 244 ∨ ¬ v 14 ∨ v 195 ∨ ¬ v 68 ∨ v 282 ∨ ¬ v 281 ∨ v 26 ∨ v 209 ∨ v 283 ∨ v 171 ∨ v 205 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b208 : v 208 := u4x2 (d4161 v h) (neg2 b173) b209 b205
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b196 : ¬ v 196 := u2x0 h.g11.c977 b79
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b45)
  have b198 : v 198 := u6x4 h.g11.c988 b43 b195 b196 b197 b199
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d5414 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 86 ∨ ¬ v 11 ∨ ¬ v 93 ∨ v 224 ∨ ¬ v 102 ∨ ¬ v 14 ∨ v 325 ∨ v 277 ∨ v 190 ∨ v 220 ∨ ¬ v 68 ∨ v 324 ∨ v 276 ∨ v 221 ∨ ¬ v 136 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b192 : v 192 := u18x1 (d5412 v h) (neg2 b86) b35 (neg2 b93) b224 (neg2 b102) (neg2 b14) b325 b277 b190 b220 (neg2 b68) b324 b276 b221 (neg2 b136) (neg2 b8) (neg2 b3)
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d5415 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 27 ∨ ¬ v 136 ∨ v 29 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b14 : v 14 := u10x0 (d5411 v h) (neg2 b27) (neg2 b136) b29 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b547 : ¬ v 547 := u2x0 h.g31.c2746 (neg2 b78)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b281 : v 281 := u10x1 (d5397 v h) (neg2 b136) b26 b29 b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b62 : v 62 := u10x0 (d5405 v h) b392 b477 b485 b26 (neg2 b78) b29 b7 (neg2 b9) (neg2 b2)
  have b21 : ¬ v 21 := u12x0 (d5410 v h) (neg2 b62) (neg2 b281) b209 b171 b547 b443 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b195 : ¬ v 195 := u2x0 h.g11.c976 (neg2 b76)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b330 : ¬ v 330 := u3x0 h.g19.c1718 (neg2 b74) b26
  have b282 : ¬ v 282 := u3x0 h.g15.c1346 (neg2 b74) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b380 : v 380 := u2x0 h.g30.c2655 (neg2 b78)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b183 : v 183 := u12x3 (d5390 v h) (neg2 b244) (neg2 b62) b21 b211 b181 b29 b213 b6 b7 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b93 : v 93 := u2x1 h.g10.c940 (neg2 b183)
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b284 : ¬ v 284 := u3x0 h.g15.c1361 (neg2 b87) b26
  have b332 : ¬ v 332 := u3x0 h.g19.c1733 (neg2 b87) b26
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b86 : v 86 := u19x0 (d5413 v h) b284 b199 (neg2 b244) (neg2 b14) b195 (neg2 b68) b282 (neg2 b281) b26 b209 b283 b171 b205 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3)
  have b34 : ¬ v 34 := u20x0 (d5414 v h) (neg2 b86) (neg2 b11) (neg2 b93) b224 (neg2 b102) (neg2 b14) b325 b277 b190 b220 (neg2 b68) b324 b276 b221 (neg2 b136) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b94 : ¬ v 94 := u10x6 (d5262 v h) (neg2 b78) b286 b334 b332 b284 b26 b330 b282 b4
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b173 : ¬ v 173 := u3x0 (d5354 v h) b208 b209
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b329 : ¬ v 329 := u8x0 (d5407 v h) (neg2 b62) (neg2 b207) (neg2 b172) b477 b553 b26 (neg2 b78)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b433 : v 433 := u5x3 h.g25.c2252 b12 b431 b432 b434
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d5416 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 136 ∨ v 29 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b547 : ¬ v 547 := u2x0 h.g31.c2746 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b181 : ¬ v 181 := u2x0 h.g10.c936 (neg2 b78)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b281 : v 281 := u10x1 (d5397 v h) (neg2 b136) b26 b29 b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b282 : ¬ v 282 := u3x0 h.g15.c1346 (neg2 b74) b26
  have b62 : v 62 := u10x0 (d5405 v h) b392 b477 b485 b26 (neg2 b78) b29 b7 (neg2 b9) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b276 : ¬ v 276 := u2x0 h.g14.c1293 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b180 : ¬ v 180 := u2x0 h.g10.c934 (neg2 b72)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b21 : ¬ v 21 := u12x0 (d5410 v h) (neg2 b62) (neg2 b281) b209 b171 b547 b443 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b2)
  have b244 : ¬ v 244 := u10x0 (d5415 v h) (neg2 b27) (neg2 b136) b29 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b173 : ¬ v 173 := u4x3 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b20 : v 20 := u3x2 h.g12.c1039 (neg2 b207) (neg2 b86)
  have b329 : ¬ v 329 := u8x0 (d5407 v h) (neg2 b62) (neg2 b207) (neg2 b172) b477 b553 b26 (neg2 b78)
  have b284 : ¬ v 284 := u3x0 h.g15.c1361 (neg2 b87) b26
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b278 : ¬ v 278 := u3x0 h.g15.c1315 (neg2 b86) b17
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b375 : ¬ v 375 := u4x2 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b413)
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b96 : ¬ v 96 := u3x1 h.g13.c1186 (neg2 b243) b45
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b280 : v 280 := u6x5 h.g14.c1288 (neg2 b275) b276 b277 b278 b279
  have b286 : v 286 := u6x5 h.g15.c1333 (neg2 b281) b282 b283 b284 b285
  have b100 : ¬ v 100 := u3x1 h.g15.c1329 (neg2 b280) b17
  have b101 : ¬ v 101 := u3x1 h.g15.c1375 (neg2 b286) b26
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b182 : v 182 := u6x3 h.g11.c946 b6 b180 b181 b183 b184
  have b212 : v 212 := u6x3 h.g12.c1070 b7 b210 b211 b213 b214
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d5418 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 494 ∨ v 27 ∨ v 392 ∨ v 491 ∨ v 391 ∨ v 487 ∨ v 29 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b491 : ¬ v 491 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b487 : ¬ v 487 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b493 : v 493 := u5x3 h.g28.c2493 b29 b491 b492 b494
  have b293 : v 293 := u2x1 h.g28.c2487 (neg2 b493)
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  have b341 : ¬ v 341 := u2x1 h.g23.c2102 (neg2 b394)
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  exact u2x2 h.g28.c2479 (neg2 b490) b341

theorem d5419 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 214 ∨ v 212 ∨ ¬ v 136 ∨ v 213 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  exact u2x2 h.g12.c1060 (neg2 b211) (neg2 b58)

theorem d5420 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 29 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b27 : ¬ v 27 := u9x0 (d5416 v h) (neg2 b136) b29 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b62 : ¬ v 62 := u6x0 (d5419 v h) b214 b212 (neg2 b136) b213 b7
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b494 : v 494 := u11x1 (d5418 v h) b62 b27 b392 b491 b391 b487 b29 b7 (neg2 b9) (neg2 b5)
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  exact u2x2 h.g28.c2476 (neg2 b489) b293

theorem d5421 (v : Nat → Prop) (h : Inputs v) : v 486 ∨ v 62 ∨ ¬ v 78 ∨ v 26 ∨ v 136 ∨ v 29 ∨ v 1 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b486 : ¬ v 486 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b539 : ¬ v 539 := u2x0 h.g30.c2664 (neg2 b78)
  have b494 : v 494 := u9x1 (d5394 v h) b62 b486 b491 b483 b26 b29 (neg2 b9) (neg2 b2)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  exact u2x2 h.g7.c622 (neg2 b69) b84

theorem d5422 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 78 ∨ v 26 ∨ v 136 ∨ v 29 ∨ v 1 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b539 : ¬ v 539 := u2x0 h.g30.c2664 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b486 : v 486 := u11x0 (d5421 v h) b62 (neg2 b78) b26 b136 b29 b1 b6 b7 (neg2 b9) (neg2 b2)
  have b341 : v 341 := u2x1 h.g28.c2468 (neg2 b486)
  have b329 : ¬ v 329 := u2x1 h.g28.c2469 (neg2 b486)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b493 : v 493 := u5x3 h.g28.c2493 b29 b491 b492 b494
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b293 : v 293 := u2x1 h.g28.c2487 (neg2 b493)
  have b392 : v 392 := u10x1 (d5405 v h) b62 b477 b485 b26 (neg2 b78) b29 b7 (neg2 b9) (neg2 b2)
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  exact u2x2 h.g7.c622 (neg2 b69) b84

theorem d5423 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 580 ∨ v 476 ∨ ¬ v 14 ∨ ¬ v 94 ∨ v 579 ∨ v 475 ∨ v 26 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b28 : v 28 := u3x2 h.g35.c3110 (neg2 b581) (neg2 b293)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  exact u4x4 h.g2.c217 (neg2 b8) (neg2 b14) (neg2 b28) (neg2 b31)

theorem d5425 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 477 ∨ v 413 ∨ v 476 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u2x1 h.g6.c589 b57
  have b60 : ¬ v 60 := u2x1 h.g7.c591 b57
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d5426 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 281 ∨ v 26 ∨ v 136 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b135 : v 135 := u4x2 (d5085 v h) b136 b137 b6
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b64 : ¬ v 64 := u2x1 h.g8.c743 (neg2 b135)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b51 : ¬ v 51 := u8x1 (d5396 v h) (neg2 b11) b431 b432 b433 (neg2 b10) (neg2 b9) (neg2 b5)
  exact u2x2 h.g25.c2218 (neg2 b422) b51

theorem d5427 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 413 ∨ v 62 ∨ v 26 ∨ v 29 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b58 : v 58 := u2x1 h.g6.c589 b57
  have b59 : ¬ v 59 := u2x1 h.g6.c590 b57
  have b60 : ¬ v 60 := u2x1 h.g7.c591 b57
  have b477 : v 477 := u5x1 (d5425 v h) b57 b413 b476 b26
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b341 : ¬ v 341 := u2x1 h.g23.c2102 (neg2 b394)
  have b494 : v 494 := u9x1 (d5394 v h) b62 b486 b491 b483 b26 b29 (neg2 b9) (neg2 b2)
  exact u2x2 h.g28.c2490 (neg2 b494) b341

theorem d5428 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ ¬ v 80 ∨ v 62 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2531 (neg2 b80)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b494 : v 494 := u5x4 h.g28.c2493 b29 b491 b492 b493
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  exact u4x4 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50) (neg2 b53)

theorem d5429 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 541 ∨ v 393 ∨ v 68 ∨ ¬ v 378 ∨ v 136 ∨ v 1 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b541 : ¬ v 541 := fun z => rejected (Or.inr (Or.inl z))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  exact u2x2 h.g7.c622 (neg2 b69) b84

theorem d5430 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 62 ∨ v 26 ∨ v 136 ∨ v 29 ∨ v 1 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b211 : v 211 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b379 : v 379 := u2x0 h.g29.c2531 (neg2 b80)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b293 : v 293 := u7x0 (d5428 v h) (neg2 b80) b62 b26 b29 (neg2 b9) (neg2 b2)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b341 : ¬ v 341 := u9x0 (d5429 v h) b541 b393 b68 (neg2 b378) b136 b1 b6 b7
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  exact u9x9 (d5394 v h) b62 b494 b486 b491 b483 b26 b29 (neg2 b9) (neg2 b2)

theorem d5431 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 244 ∨ v 26 ∨ v 136 ∨ v 29 ∨ v 6 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b244 : ¬ v 244 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d5432 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 293 ∨ ¬ v 378 ∨ v 136 ∨ v 1 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b68 : v 68 := u9x3 (d5429 v h) (neg2 b341) b541 b393 (neg2 b378) b136 b1 b6 b7
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  exact u2x2 h.g23.c2096 (neg2 b392) b59

theorem d5433 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 62 ∨ v 26 ∨ v 136 ∨ v 29 ∨ v 1 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b379 : v 379 := u2x0 h.g29.c2531 (neg2 b80)
  have b293 : v 293 := u7x0 (d5428 v h) (neg2 b80) b62 b26 b29 (neg2 b9) (neg2 b2)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b341 : ¬ v 341 := u7x0 (d5432 v h) (neg2 b293) (neg2 b378) b136 b1 b6 b7
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  exact u9x9 (d5394 v h) b62 b494 b486 b491 b483 b26 b29 (neg2 b9) (neg2 b2)

theorem d5434 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 26 ∨ v 136 ∨ v 29 ∨ v 213 ∨ v 1 ∨ v 4 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b211 : ¬ v 211 := u10x0 (d5430 v h) b62 b26 b136 b29 b1 b6 b7 (neg2 b9) (neg2 b2)
  have b80 : ¬ v 80 := u10x0 (d5433 v h) b62 b26 b136 b29 b1 b6 b7 (neg2 b9) (neg2 b2)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b244 : v 244 := u8x1 (d5431 v h) b80 b26 b136 b29 b6 (neg2 b9) (neg2 b5)
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b210 : v 210 := u6x1 h.g12.c1070 b7 b211 b212 b213 b214
  have b57 : ¬ v 57 := u2x1 h.g12.c1058 (neg2 b210)
  have b58 : v 58 := u2x1 h.g6.c589 b57
  have b61 : ¬ v 61 := u2x1 h.g7.c592 b57
  have b64 : ¬ v 64 := u2x1 h.g7.c595 b57
  have b413 : v 413 := u8x1 (d5427 v h) b57 b62 b26 b29 b7 (neg2 b9) (neg2 b2)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b545 : ¬ v 545 := u3x0 h.g31.c2729 (neg2 b281) b4
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d5435 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 84 ∨ v 391 ∨ ¬ v 371 ∨ v 540 ∨ v 392 ∨ v 1 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b275 : ¬ v 275 := u6x2 (d4606 v h) b1 b542 b540 (neg2 b84) (neg2 b371)
  exact u2x2 h.g23.c2098 (neg2 b393) b275

theorem d5436 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 136 ∨ v 29 ∨ v 213 ∨ v 1 ∨ v 4 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b62 : v 62 := u12x0 (d5434 v h) b26 b136 b29 b213 b1 b4 b6 b7 (neg2 b9) (neg2 b5) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b371 : v 371 := u2x0 h.g22.c2027 (neg2 b80)
  have b378 : v 378 := u2x0 h.g27.c2405 (neg2 b80)
  have b475 : ¬ v 475 := u2x0 h.g27.c2414 (neg2 b80)
  have b476 : ¬ v 476 := u2x0 h.g27.c2426 (neg2 b80)
  have b539 : ¬ v 539 := u2x0 h.g30.c2666 (neg2 b80)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b341 : ¬ v 341 := u8x0 (d5435 v h) (neg2 b84) b391 (neg2 b371) b540 b392 b1 b7
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  exact u3x3 h.g31.c2695 (neg2 b542) (neg2 b323) b1

theorem d5437 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 29 ∨ ¬ v 2 ∨ v 213 ∨ v 1 ∨ v 4 ∨ v 6 ∨ v 7 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : v 26 := u11x0 (d5436 v h) b136 b29 b213 b1 b4 b6 b7 (neg2 b9) (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b135 : v 135 := u5x0 (d5382 v h) b27 b29 b136 b6
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b63 : ¬ v 63 := u2x1 h.g8.c742 (neg2 b135)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b494 : v 494 := u11x1 (d5418 v h) b62 b27 b392 b491 b391 b487 b29 b7 (neg2 b9) (neg2 b5)
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b293 : ¬ v 293 := u7x1 (d5432 v h) (neg2 b341) (neg2 b378) b136 b1 b6 b7
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  exact u5x5 h.g28.c2482 b27 b487 b488 b489 b490

theorem d5438 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b136 : ¬ v 136 := u8x0 (d5420 v h) b29 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u10x10 (d5437 v h) b136 b29 (neg2 b2) b213 b1 b4 b6 b7 (neg2 b9) (neg2 b5)

theorem d5439 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ v 488 ∨ ¬ v 136 ∨ v 27 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b485 : v 485 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  have b341 : ¬ v 341 := u2x1 h.g23.c2102 (neg2 b394)
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  exact u2x2 h.g28.c2479 (neg2 b490) b341

theorem d5440 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 136 ∨ v 26 ∨ v 27 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b485 : ¬ v 485 := u7x0 (d5439 v h) b488 (neg2 b136) b27 b7 (neg2 b5) (neg2 b2)
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b341 : v 341 := u2x1 h.g28.c2468 (neg2 b486)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b293 : ¬ v 293 := u2x1 h.g23.c2099 (neg2 b393)
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  exact u2x2 h.g28.c2476 (neg2 b489) b293

theorem d5441 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 444 ∨ v 608 ∨ ¬ v 62 ∨ ¬ v 136 ∨ v 26 ∨ v 27 ∨ v 213 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b380 : v 380 := u2x0 h.g30.c2655 (neg2 b78)
  have b431 : ¬ v 431 := u2x0 h.g25.c2243 (neg2 b380)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b432 : ¬ v 432 := u2x0 h.g25.c2244 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b11 : ¬ v 11 := u8x0 (d5396 v h) (neg2 b51) b431 b432 b433 (neg2 b10) (neg2 b9) (neg2 b5)
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b609 : ¬ v 609 := u3x0 h.g38.c3406 (neg2 b287) b27
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d5442 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 553 ∨ v 608 ∨ v 552 ∨ v 171 ∨ ¬ v 78 ∨ v 26 ∨ v 27 ∨ ¬ v 29 ∨ v 170 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b554 : v 554 := u5x4 h.g32.c2784 (neg2 b87) b551 b552 b553
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b173 : v 173 := u4x1 (d4831 v h) b172 b170 b171
  have b353 : v 353 := u2x1 h.g32.c2817 (neg2 b554)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b414 : ¬ v 414 := u3x0 h.g25.c2195 (neg2 b353) b12
  have b610 : ¬ v 610 := u3x0 h.g38.c3417 (neg2 b353) b30
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  exact u6x6 (d4425 v h) (neg2 b78) b26 b608 b414 b610 (neg2 b101)

theorem d5443 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 608 ∨ v 552 ∨ ¬ v 62 ∨ ¬ v 136 ∨ v 26 ∨ ¬ v 29 ∨ v 213 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b281 : v 281 := u12x0 (d5441 v h) b444 b608 (neg2 b62) (neg2 b136) b26 b27 b213 b7 (neg2 b10) (neg2 b9) (neg2 b5)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b212 : ¬ v 212 := u12x0 (d5442 v h) b553 b608 b552 b171 (neg2 b78) b26 b27 (neg2 b29) b170 (neg2 b10) (neg2 b9)
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d5444 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 62 ∨ v 171 ∨ ¬ v 136 ∨ v 28 ∨ v 26 ∨ v 27 ∨ v 25 ∨ ¬ v 29 ∨ v 170 ∨ v 213 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b68 : v 68 := u4x3 (d5136 v h) (neg2 b136) b26 b25
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b101 : ¬ v 101 := u6x5 (d4432 v h) (neg2 b58) b375 b608 b25 b610
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b553 : ¬ v 553 := u3x0 h.g32.c2810 (neg2 b275) b25
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  exact u12x12 (d5442 v h) (neg2 b212) b553 b608 b552 b171 (neg2 b78) b26 b27 (neg2 b29) b170 (neg2 b10) (neg2 b9)

theorem d5445 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 28 ∨ v 25 ∨ ¬ v 29 ∨ v 213 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b444 : v 444 := u12x0 (d5443 v h) b608 b552 (neg2 b62) (neg2 b136) b26 (neg2 b29) b213 b7 (neg2 b10) (neg2 b9) (neg2 b5)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b476 : ¬ v 476 := u3x0 h.g27.c2429 (neg2 b61) b27
  have b341 : ¬ v 341 := u14x0 (d5444 v h) (neg2 b62) b171 (neg2 b136) b28 b26 b27 b25 (neg2 b29) b170 b213 b7 (neg2 b10) (neg2 b9)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b553 : ¬ v 553 := u3x0 h.g32.c2813 (neg2 b293) b28
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b212 : ¬ v 212 := u12x0 (d5442 v h) b553 b608 b552 b171 (neg2 b78) b26 b27 (neg2 b29) b170 (neg2 b10) (neg2 b9)
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  exact u5x5 h.g38.c3378 (neg2 b101) b607 b608 b609 b610

theorem d5446 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 135 ∨ v 62 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u2x1 h.g8.c740 (neg2 b135)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c739 (neg2 b135)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d5447 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ v 62 ∨ v 136 ∨ v 28 ∨ v 26 ∨ v 27 ∨ v 13 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : ¬ v 209 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b137 : ¬ v 137 := u4x0 (d4810 v h) b6 b173 b170
  have b135 : v 135 := u4x2 (d5085 v h) b136 b137 b6
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b65 : ¬ v 65 := u2x1 h.g8.c744 (neg2 b135)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b205 : ¬ v 205 := u2x0 h.g11.c1013 b74
  have b171 : ¬ v 171 := u3x0 h.g10.c894 (neg2 b80) b27
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b206 : ¬ v 206 := u2x1 h.g41.c3838 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b341 : v 341 := u7x0 (d5446 v h) (neg2 b135) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : ¬ v 311 := u3x1 h.g23.c2062 (neg2 b374) b13
  exact u2x2 h.g35.c3106 (neg2 b581) b311

theorem d5448 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 341 ∨ v 62 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d5449 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 341 ∨ v 62 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d5450 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 212 ∨ v 214 ∨ v 62 ∨ v 26 ∨ v 27 ∨ v 213 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b58 : ¬ v 58 := u7x0 (d5449 v h) b341 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b376 : v 376 := u2x0 h.g24.c2153 (neg2 b80)
  have b377 : v 377 := u2x0 h.g26.c2279 (neg2 b80)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b489 : v 489 := u5x3 h.g28.c2482 b27 b487 b488 b490
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d5451 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 293 ∨ v 62 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b490 : v 490 := u5x4 h.g28.c2482 b27 b487 b488 b489
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d5452 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 212 ∨ v 214 ∨ v 213 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b57 : v 57 := u2x0 h.g7.c591 (neg2 b60)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  exact u6x6 h.g12.c1070 b7 b210 b211 b212 b213 b214

theorem d5453 (v : Nat → Prop) (h : Inputs v) : v 212 ∨ v 214 ∨ v 62 ∨ v 136 ∨ v 26 ∨ v 27 ∨ v 213 ∨ v 1 ∨ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : ¬ v 212 := fun z => rejected (Or.inl z)
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b341 : v 341 := u10x0 (d5450 v h) b212 b214 b62 b26 b27 b213 b7 (neg2 b5) (neg2 b2)
  have b293 : ¬ v 293 := u7x1 (d5432 v h) (neg2 b341) (neg2 b378) b136 b1 b6 b7
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b376 : v 376 := u5x0 (d5452 v h) b212 b214 b213 b7
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b487 : v 487 := u5x1 h.g28.c2482 b27 b488 b489 b490
  have b377 : ¬ v 377 := u2x1 h.g28.c2473 (neg2 b487)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b80 : ¬ v 80 := u2x1 h.g26.c2279 b377
  have b57 : v 57 := u2x0 h.g7.c592 (neg2 b61)
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  exact u6x6 h.g12.c1070 b7 b210 b211 b212 b213 b214

theorem d5454 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 62 ∨ v 136 ∨ v 28 ∨ v 26 ∨ v 27 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b281 : v 281 := u7x1 (d5426 v h) (neg2 b212) b26 b136 (neg2 b10) (neg2 b9) (neg2 b5)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b135 : v 135 := u4x2 (d5085 v h) b136 b137 b6
  have b64 : ¬ v 64 := u2x1 h.g8.c743 (neg2 b135)
  have b341 : v 341 := u7x0 (d5446 v h) (neg2 b135) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  exact u5x5 h.g32.c2784 (neg2 b87) b551 b552 b553 b554

theorem d5455 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ v 296 ∨ v 294 ∨ ¬ v 173 ∨ v 490 ∨ v 298 ∨ v 488 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b485 : v 485 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inl z))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b489 : ¬ v 489 := u2x0 h.g28.c2478 b43
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b487 : v 487 := u5x1 h.g28.c2482 b27 b488 b489 b490
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b377 : ¬ v 377 := u2x1 h.g28.c2473 (neg2 b487)
  have b295 : v 295 := u6x2 h.g16.c1423 (neg2 b293) b294 b296 b297 b298
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  exact u2x2 h.g16.c1439 (neg2 b295) b82

theorem d5456 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 294 ∨ v 68 ∨ ¬ v 173 ∨ ¬ v 137 ∨ v 78 ∨ v 135 ∨ v 490 ∨ v 486 ∨ ¬ v 15 ∨ v 33 ∨ v 298 ∨ v 71 ∨ v 189 ∨ v 488 ∨ v 484 ∨ v 25 ∨ ¬ v 29 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b485 : ¬ v 485 := u10x0 (d5455 v h) b296 b294 (neg2 b173) b490 b298 b488 b27 (neg2 b5) (neg2 b2)
  have b483 : v 483 := u5x1 h.g28.c2471 b26 b484 b485 b486
  have b376 : ¬ v 376 := u2x1 h.g28.c2462 (neg2 b483)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b79 : ¬ v 79 := u2x1 h.g24.c2152 b376
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b256 : ¬ v 256 := u2x0 h.g14.c1225 b81
  have b255 : ¬ v 255 := u2x0 h.g14.c1224 (neg2 b73)
  have b183 : v 183 := u6x4 (d5151 v h) b78 b181 b135 b184 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b259 : v 259 := u6x5 h.g14.c1236 b21 b255 b256 b257 b258
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d5457 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 15 ∨ v 33 ∨ v 298 ∨ v 71 ∨ v 286 ∨ v 334 ∨ v 189 ∨ v 242 ∨ v 241 ∨ v 62 ∨ v 136 ∨ v 25 ∨ ¬ v 29 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b135 : ¬ v 135 := u7x1 (d5446 v h) b341 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b78 : ¬ v 78 := u7x0 (d5448 v h) b341 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b58 : ¬ v 58 := u7x0 (d5449 v h) b341 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b366 : ¬ v 366 := u3x0 h.g22.c1988 (neg2 b72) b16
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b368 : ¬ v 368 := u3x0 h.g22.c2003 (neg2 b85) b16
  have b74 : ¬ v 74 := u23x0 (d5456 v h) b294 b68 (neg2 b173) (neg2 b137) b78 b135 b490 b486 (neg2 b15) b33 b298 b71 b189 b488 b484 b25 (neg2 b29) b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b60 : ¬ v 60 := u2x1 h.g11.c1005 b74
  have b66 : ¬ v 66 := u2x1 h.g11.c1011 b74
  have b411 : ¬ v 411 := u2x0 h.g24.c2162 (neg2 b80)
  have b611 : ¬ v 611 := u2x0 h.g38.c3424 (neg2 b80)
  have b331 : ¬ v 331 := u3x0 h.g19.c1726 (neg2 b80) b26
  have b283 : ¬ v 283 := u3x0 h.g15.c1354 (neg2 b80) b26
  have b367 : ¬ v 367 := u3x0 h.g22.c1998 (neg2 b80) b32
  have b319 : ¬ v 319 := u3x0 h.g18.c1626 (neg2 b80) b32
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b18 : v 18 := u13x5 (d5153 v h) b136 b286 b334 b330 b282 b283 b331 b412 b411 b135 b4 b6
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  exact u14x14 (d4947 v h) (neg2 b93) b242 b368 b320 b241 b366 b318 b240 b319 b367 b612 b611 b24 b21

theorem d5458 (v : Nat → Prop) (h : Inputs v) : v 486 ∨ v 78 ∨ v 485 ∨ v 610 ∨ ¬ v 341 ∨ ¬ v 15 ∨ v 33 ∨ v 298 ∨ v 346 ∨ ¬ v 101 ∨ v 607 ∨ v 488 ∨ v 484 ∨ v 136 ∨ v 25 ∨ ¬ v 29 ∨ v 7 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b486 : ¬ v 486 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b318 : ¬ v 318 := u3x0 h.g18.c1616 (neg2 b72) b16
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b483 : v 483 := u5x1 h.g28.c2471 b26 b484 b485 b486
  have b376 : ¬ v 376 := u2x1 h.g28.c2462 (neg2 b483)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b79 : ¬ v 79 := u2x1 h.g24.c2152 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b135 : ¬ v 135 := u2x0 h.g8.c739 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b294 : ¬ v 294 := u2x0 h.g16.c1426 (neg2 b60)
  have b342 : ¬ v 342 := u2x0 h.g20.c1798 (neg2 b60)
  have b608 : ¬ v 608 := u3x0 h.g38.c3397 (neg2 b60) b26
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b490 : v 490 := u23x7 (d5456 v h) (neg2 b74) b294 b68 (neg2 b173) (neg2 b137) b78 b135 b486 (neg2 b15) b33 b298 b71 b189 b488 b484 b25 (neg2 b29) b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b51 : v 51 := u2x1 h.g28.c2481 (neg2 b490)
  have b317 : v 317 := u2x1 h.g38.c3403 (neg2 b609)
  have b320 : ¬ v 320 := u3x0 h.g18.c1631 (neg2 b85) b16
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b321 : v 321 := u5x1 (d4238 v h) b320 b319 b318 (neg2 b317)
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b97 : ¬ v 97 := u3x1 h.g18.c1642 (neg2 b321) b56
  have b345 : v 345 := u6x4 h.g20.c1795 (neg2 b341) b342 b343 b344 b346
  exact u2x2 h.g20.c1826 (neg2 b345) b97

theorem d5459 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b29 : v 29 := u7x0 (d5438 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b136 : ¬ v 136 := u10x0 (d5445 v h) b28 b25 (neg2 b29) b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b607 : ¬ v 607 := u3x0 h.g38.c3390 (neg2 b378) b28
  have b209 : v 209 := u11x0 (d5447 v h) b62 b136 b28 b26 b27 b13 b6 b7 (neg2 b5) (neg2 b2)
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b241 : ¬ v 241 := u2x1 h.g42.c3935 (neg2 b209)
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b71 : ¬ v 71 := u3x0 h.g7.c639 (neg2 b101) b25
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b212 : ¬ v 212 := u10x0 (d5454 v h) b62 b136 b28 b26 b27 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b214 : v 214 := u12x1 (d5453 v h) b212 b62 b136 b26 b27 b213 b1 b6 b7 (neg2 b5) (neg2 b2)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b341 : v 341 := u19x0 (d5457 v h) (neg2 b15) b33 b298 b71 b286 b334 b189 b242 b241 b62 b136 b25 (neg2 b29) b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b293 : ¬ v 293 := u7x1 (d5432 v h) (neg2 b341) (neg2 b378) b136 b1 b6 b7
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b78 : ¬ v 78 := u7x0 (d5451 v h) b293 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b486 : v 486 := u21x0 (d5458 v h) b78 b485 b610 (neg2 b341) (neg2 b15) b33 b298 b346 (neg2 b101) b607 b488 b484 b136 b25 (neg2 b29) b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b487 : v 487 := u5x1 h.g28.c2482 b27 b488 b489 b490
  have b377 : ¬ v 377 := u2x1 h.g28.c2473 (neg2 b487)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b171 : ¬ v 171 := u2x0 h.g10.c891 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  exact u6x6 h.g20.c1795 (neg2 b341) b342 b343 b344 b345 b346

theorem d5460 (v : Nat → Prop) (h : Inputs v) : v 214 ∨ v 478 ∨ v 154 ∨ v 153 ∨ v 150 ∨ ¬ v 137 ∨ v 210 ∨ v 540 ∨ v 373 ∨ v 67 ∨ v 26 ∨ v 25 ∨ ¬ v 29 ∨ v 213 ∨ v 7 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b214 : ¬ v 214 := fun z => rejected (Or.inl z)
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b376 : v 376 := u5x0 (d5452 v h) b212 b214 b213 b7
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b151 : ¬ v 151 := u2x0 h.g9.c812 (neg2 b80)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b476 : ¬ v 476 := u2x0 h.g27.c2426 (neg2 b80)
  have b539 : ¬ v 539 := u2x0 h.g30.c2666 (neg2 b80)
  have b68 : ¬ v 68 := u3x0 h.g7.c618 (neg2 b80) b25
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  exact u2x2 h.g31.c2694 (neg2 b542) b353

theorem d5461 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 484 ∨ v 341 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b29 : v 29 := u7x0 (d5438 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b62 : v 62 := u7x0 (d5459 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b136 : ¬ v 136 := u10x0 (d5445 v h) b28 b25 (neg2 b29) b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b214 : v 214 := u16x0 (d5460 v h) b478 b154 b153 b150 (neg2 b137) b210 b540 b373 b67 b26 b25 (neg2 b29) b213 b7 (neg2 b9)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b71 : ¬ v 71 := u2x0 h.g40.c3576 (neg2 b137)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b78 : ¬ v 78 := u2x1 h.g24.c2151 b376
  have b79 : ¬ v 79 := u2x1 h.g24.c2152 b376
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b488 : v 488 := u23x14 (d5456 v h) (neg2 b74) b294 b68 (neg2 b173) (neg2 b137) b78 b135 b490 b486 (neg2 b15) b33 b298 b71 b189 b484 b25 (neg2 b29) b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b183 : v 183 := u6x4 (d5151 v h) b78 b181 b135 b184 b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : ¬ v 61 := u2x1 h.g28.c2475 (neg2 b488)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 h.g27.c2420 (neg2 b377) b27
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b297 : v 297 := u6x4 h.g16.c1423 (neg2 b293) b294 b295 b296 b298
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u3x2 h.g16.c1457 (neg2 b297) (neg2 b93)
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d5462 (v : Nat → Prop) (h : Inputs v) : v 484 ∨ v 341 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b484 : ¬ v 484 := fun z => rejected (Or.inl z)
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b29 : v 29 := u7x0 (d5438 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b62 : v 62 := u7x0 (d5459 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b136 : ¬ v 136 := u10x0 (d5445 v h) b28 b25 (neg2 b29) b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b376 : v 376 := u9x0 (d5461 v h) b484 b341 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b84 : ¬ v 84 := u3x1 h.g16.c1448 (neg2 b296) b7
  have b58 : ¬ v 58 := u2x1 h.g23.c2033 (neg2 b372)
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u4x4 (d4331 v h) (neg2 b137) b69 b68 b67

theorem d5464 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ v 443 ∨ v 61 ∨ v 412 ∨ v 16 ∨ v 27 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b609 : v 609 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b317 : v 317 := u2x1 h.g38.c3403 (neg2 b609)
  have b287 : ¬ v 287 := u3x1 h.g38.c3406 (neg2 b609) b27
  have b413 : ¬ v 413 := u3x0 h.g24.c2189 (neg2 b317) b16
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d5465 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 61 ∨ v 607 ∨ v 412 ∨ v 16 ∨ ¬ v 101 ∨ v 608 ∨ v 27 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b609 : ¬ v 609 := u7x0 (d5464 v h) b443 b61 b412 b16 b27 b6
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d5466 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 607 ∨ v 412 ∨ ¬ v 376 ∨ v 32 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 101 ∨ v 608 ∨ v 27 ∨ v 6 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inl z))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b443 : v 443 := u9x0 (d5465 v h) b61 b607 b412 b16 (neg2 b101) b608 b27 b6
  have b18 : v 18 := u3x2 h.g26.c2293 (neg2 b443) (neg2 b376)
  have b24 : v 24 := u3x2 h.g26.c2298 (neg2 b443) (neg2 b382)
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d5467 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u7x0 (d5438 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b62 : v 62 := u7x0 (d5459 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b136 : ¬ v 136 := u10x0 (d5445 v h) b28 b25 (neg2 b29) b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b456 : ¬ v 456 := u2x0 h.g26.c2349 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b214 : v 214 := u16x0 (d5460 v h) b478 b154 b153 b150 (neg2 b137) b210 b540 b373 b67 b26 b25 (neg2 b29) b213 b7 (neg2 b9)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b484 : v 484 := u8x0 (d5462 v h) b341 (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b60 : ¬ v 60 := u2x1 h.g28.c2464 (neg2 b484)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b476 : ¬ v 476 := u12x0 (d5466 v h) b607 b412 (neg2 b376) b32 b16 (neg2 b15) (neg2 b101) b608 b27 b6 (neg2 b2)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b609 : ¬ v 609 := u3x0 h.g38.c3407 (neg2 b293) b28
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b411 : v 411 := u4x0 h.g24.c2157 b412 b413 b414
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b78 : ¬ v 78 := u2x1 h.g24.c2160 (neg2 b411)
  have b79 : ¬ v 79 := u2x1 h.g24.c2161 (neg2 b411)
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  have b381 : ¬ v 381 := u3x1 h.g23.c2045 (neg2 b372) b13
  have b181 : ¬ v 181 := u2x0 h.g10.c935 b79
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b455 : ¬ v 455 := u2x0 h.g26.c2346 b377
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b183 : v 183 := u6x4 (d5151 v h) b78 b181 b135 b184 b6
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b20 : v 20 := u5x0 h.g27.c2356 b455 b456 b457 b458
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20) (neg2 b23)

theorem d5468 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b13 : ¬ v 13 := u7x0 (d5387 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b29 : v 29 := u7x0 (d5438 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b136 : ¬ v 136 := u10x0 (d5445 v h) b28 b25 (neg2 b29) b213 b7 (neg2 b10) (neg2 b9) (neg2 b5) (neg2 b2)
  have b62 : v 62 := u7x0 (d5459 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b342 : ¬ v 342 := u2x0 h.g20.c1800 (neg2 b62)
  have b343 : ¬ v 343 := u2x0 h.g20.c1812 (neg2 b62)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b209 : v 209 := u3x2 (d5226 v h) (neg2 b173) b27
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : v 101 := u2x1 h.g12.c1050 (neg2 b209)
  have b98 : ¬ v 98 := u3x1 h.g12.c1051 (neg2 b209) b7
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b36 : v 36 := u3x2 h.g12.c1054 (neg2 b209) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b341 : v 341 := u7x0 (d5467 v h) (neg2 b10) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b610 : ¬ v 610 := u3x0 h.g38.c3415 (neg2 b341) b28
  have b58 : ¬ v 58 := u6x0 (d4432 v h) b375 b608 b25 b610 (neg2 b101)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b345 : v 345 := u6x4 h.g20.c1795 (neg2 b341) b342 b343 b344 b346
  have b91 : ¬ v 91 := u3x1 h.g20.c1827 (neg2 b345) b7
  have b20 : v 20 := u3x2 h.g20.c1829 (neg2 b345) (neg2 b93)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u4x4 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d5469 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 341 ∨ v 62 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  exact u9x9 (d5394 v h) b62 b494 b486 b491 b483 b26 b29 (neg2 b9) (neg2 b2)

theorem d5470 (v : Nat → Prop) (h : Inputs v) : v 483 ∨ ¬ v 137 ∨ v 294 ∨ ¬ v 244 ∨ v 297 ∨ v 341 ∨ v 62 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b483 : ¬ v 483 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b491 : v 491 := u9x3 (d5394 v h) b62 b494 b486 b483 b26 b29 (neg2 b9) (neg2 b2)
  have b293 : v 293 := u2x1 h.g28.c2465 (neg2 b485)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b103 : ¬ v 103 := u3x1 h.g13.c1193 (neg2 b244) b45
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  exact u3x3 h.g16.c1448 (neg2 b296) (neg2 b84) b7

theorem d5471 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 155 ∨ ¬ v 30 ∨ v 158 ∨ v 159 ∨ v 156 ∨ ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35)
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d5473 (v : Nat → Prop) (h : Inputs v) : v 483 ∨ v 297 ∨ v 341 ∨ v 62 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b483 : ¬ v 483 := fun z => rejected (Or.inl z)
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u7x0 (d5469 v h) b341 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b491 : v 491 := u9x3 (d5394 v h) b62 b494 b486 b483 b26 b29 (neg2 b9) (neg2 b2)
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b80 : ¬ v 80 := u2x1 h.g29.c2531 b379
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b294 : ¬ v 294 := u2x0 h.g16.c1429 (neg2 b63)
  have b244 : v 244 := u8x1 (d5431 v h) b80 b26 b136 b29 b6 (neg2 b9) (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  exact u12x12 (d5470 v h) b483 (neg2 b137) b294 (neg2 b244) b297 b341 b62 b7 b26 b29 (neg2 b9) (neg2 b2)

theorem d5474 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 16 ∨ v 35 ∨ v 158 ∨ v 302 ∨ v 350 ∨ ¬ v 102 ∨ ¬ v 69 ∨ v 349 ∨ v 301 ∨ v 191 ∨ v 111 ∨ ¬ v 60 ∨ v 156 ∨ ¬ v 213 ∨ ¬ v 378 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b507 : v 507 := u12x10 (d5078 v h) (neg2 b74) b304 b352 b351 b303 b302 b350 b29 b349 b301 b508
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b36 : v 36 := u3x2 h.g29.c2547 (neg2 b507) (neg2 b378)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  exact u2x2 h.g7.c663 (neg2 b112) b22

theorem d5475 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 78 ∨ ¬ v 213 ∨ ¬ v 378 ∨ ¬ v 27 ∨ v 6 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b79 : ¬ v 79 := u2x1 h.g24.c2152 b376
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b135 : ¬ v 135 := u2x0 h.g8.c739 (neg2 b60)
  have b74 : v 74 := u2x0 h.g11.c1005 (neg2 b60)
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b244 : v 244 := u8x1 (d5431 v h) b80 b26 b136 b29 b6 (neg2 b9) (neg2 b5)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b35 : ¬ v 35 := u9x0 (d5471 v h) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b20 : ¬ v 20 := u21x0 (d5474 v h) (neg2 b16) b35 b158 b302 b350 (neg2 b102) (neg2 b69) b349 b301 b191 b111 (neg2 b60) b156 (neg2 b213) (neg2 b378) b29 (neg2 b9) (neg2 b8) (neg2 b3) (neg2 b2)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  exact u3x3 (d4959 v h) (neg2 b173) b209 b20

theorem d5476 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 213 ∨ v 62 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b78 : ¬ v 78 := u7x0 (d5469 v h) b341 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b376 : v 376 := u13x0 (d5475 v h) b78 (neg2 b213) (neg2 b378) (neg2 b27) b6 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b491 : v 491 := u9x3 (d5394 v h) b62 b494 b486 b483 b26 b29 (neg2 b9) (neg2 b2)
  have b297 : v 297 := u11x1 (d5473 v h) b483 b341 b62 b6 b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b2)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b173 : ¬ v 173 := u3x0 h.g10.c910 (neg2 b96) b43
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  exact u6x6 (d5002 v h) b173 b136 b135 b171 b170 b6

theorem d5477 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 375 ∨ v 62 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  exact u10x10 (d5405 v h) b62 b392 b477 b485 b26 (neg2 b78) b29 b7 (neg2 b9) (neg2 b2)

theorem d5478 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 85 ∨ v 579 ∨ v 136 ∨ ¬ v 13 ∨ ¬ v 94 ∨ v 62 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b543 : ¬ v 543 := u2x0 h.g31.c2705 (neg2 b78)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b1 : v 1 := u10x5 (d5422 v h) b62 (neg2 b78) b26 b136 b29 b6 b7 (neg2 b9) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b281 : v 281 := u10x0 (d5356 v h) (neg2 b78) b31 b26 b29 b136 b14 (neg2 b13) b6 (neg2 b5)
  have b485 : ¬ v 485 := u2x0 h.g28.c2466 (neg2 b281)
  have b545 : ¬ v 545 := u3x0 h.g31.c2729 (neg2 b281) b4
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b392 : v 392 := u10x1 (d5405 v h) b62 b477 b485 b26 (neg2 b78) b29 b7 (neg2 b9) (neg2 b2)
  have b359 : ¬ v 359 := u3x1 h.g31.c2741 (neg2 b546) b14
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  exact u5x5 h.g35.c3081 (neg2 b94) b579 b580 b581 b582

theorem d5479 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 483 ∨ v 375 ∨ v 31 ∨ ¬ v 13 ∨ v 62 ∨ v 7 ∨ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b500 : ¬ v 500 := u2x0 h.g28.c2507 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b499 : ¬ v 499 := u2x0 h.g28.c2506 (neg2 b381)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b501 : ¬ v 501 := u2x0 h.g28.c2509 b293
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b502 : v 502 := u5x4 h.g29.c2515 b31 b499 b500 b501
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b55 : v 55 := u2x1 h.g29.c2514 (neg2 b502)
  exact u4x4 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50) (neg2 b55)

theorem d5480 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 346 ∨ v 345 ∨ v 71 ∨ v 58 ∨ ¬ v 341 ∨ v 70 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b342 : ¬ v 342 := u3x0 h.g20.c1805 (neg2 b57) b7
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b67 : ¬ v 67 := u2x0 h.g7.c604 (neg2 b63)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  exact u3x3 h.g20.c1820 (neg2 b344) (neg2 b84) b7

theorem d5483 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ ¬ v 244 ∨ v 71 ∨ ¬ v 173 ∨ v 58 ∨ v 483 ∨ ¬ v 341 ∨ v 70 ∨ v 62 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b483 : ¬ v 483 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b104 : ¬ v 104 := u3x1 h.g13.c1194 (neg2 b244) b53
  have b345 : ¬ v 345 := u2x0 h.g20.c1826 b97
  have b491 : v 491 := u5x1 h.g28.c2493 b29 b492 b493 b494
  have b346 : ¬ v 346 := u2x0 h.g20.c1833 b104
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  exact u8x8 (d5480 v h) b379 b346 b345 b71 b58 (neg2 b341) b70 b7

theorem d5484 (v : Nat → Prop) (h : Inputs v) : v 135 ∨ ¬ v 376 ∨ ¬ v 341 ∨ v 70 ∨ ¬ v 13 ∨ ¬ v 94 ∨ v 62 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : ¬ v 135 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b58 : ¬ v 58 := u9x0 (d5479 v h) b483 b375 b31 (neg2 b13) b62 b7 b26 (neg2 b2)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b136 : ¬ v 136 := u8x0 (d5477 v h) b375 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3576 (neg2 b137)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b78 : ¬ v 78 := u16x0 (d5478 v h) (neg2 b85) b579 b136 (neg2 b13) (neg2 b94) b62 (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b3) (neg2 b2)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b293 : v 293 := u15x0 (d5483 v h) (neg2 b244) b71 (neg2 b173) b58 b483 (neg2 b341) b70 b62 b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b2)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  exact u3x3 h.g23.c2053 (neg2 b373) (neg2 b64) b11

theorem d5485 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 375 ∨ v 62 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b59 : ¬ v 59 := u2x1 h.g8.c738 (neg2 b135)
  have b74 : ¬ v 74 := u3x1 h.g8.c748 (neg2 b135) b26
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b80 : v 80 := u2x1 h.g11.c1003 b74
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b293 : v 293 := u7x0 (d5428 v h) (neg2 b80) b62 b26 b29 (neg2 b9) (neg2 b2)
  exact u3x3 h.g23.c2059 (neg2 b374) (neg2 b293) b7

theorem d5486 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 62 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b341 : v 341 := u13x0 (d5476 v h) (neg2 b213) b62 (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b135 : ¬ v 135 := u8x0 (d5485 v h) b375 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b376 : ¬ v 376 := u17x1 (d5484 v h) b135 (neg2 b341) b70 (neg2 b13) (neg2 b94) b62 (neg2 b27) b6 b7 b26 b29 b10 (neg2 b9) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : ¬ v 78 := u2x1 h.g24.c2151 b376
  exact u13x13 (d5475 v h) b376 b78 (neg2 b213) (neg2 b378) (neg2 b27) b6 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5487 (v : Nat → Prop) (h : Inputs v) : v 483 ∨ v 341 ∨ v 62 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b483 : ¬ v 483 := fun z => rejected (Or.inl z)
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u7x0 (d5469 v h) b341 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b297 : v 297 := u11x1 (d5473 v h) b483 b341 b62 b6 b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b2)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b491 : v 491 := u9x3 (d5394 v h) b62 b494 b486 b483 b26 b29 (neg2 b9) (neg2 b2)
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b173 : ¬ v 173 := u3x0 h.g10.c910 (neg2 b96) b43
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  exact u6x6 (d5002 v h) b173 b136 b135 b171 b170 b6

theorem d5488 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 213 ∨ v 62 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u7x0 (d5469 v h) b341 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b483 : v 483 := u10x0 (d5487 v h) b341 b62 b6 b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b2)
  have b376 : ¬ v 376 := u2x1 h.g28.c2462 (neg2 b483)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b135 : ¬ v 135 := u2x0 h.g8.c739 (neg2 b60)
  have b244 : v 244 := u8x1 (d5431 v h) b80 b26 b136 b29 b6 (neg2 b9) (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u5x5 (d5452 v h) b376 b212 b214 b213 b7

theorem d5490 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 154 ∨ v 153 ∨ ¬ v 244 ∨ ¬ v 173 ∨ ¬ v 137 ∨ ¬ v 341 ∨ v 213 ∨ v 62 ∨ ¬ v 27 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b376 : v 376 := u5x0 (d5452 v h) b212 b214 b213 b7
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b71 : ¬ v 71 := u2x0 h.g40.c3576 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 h.g40.c3567 (neg2 b137)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b293 : v 293 := u15x0 (d5483 v h) (neg2 b244) b71 (neg2 b173) b58 b483 (neg2 b341) b70 b62 b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b2)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b151 : ¬ v 151 := u2x0 h.g9.c812 (neg2 b80)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b540 : v 540 := u5x2 h.g30.c2661 (neg2 b84) b539 b541 b542
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  exact u3x3 h.g23.c2053 (neg2 b373) (neg2 b64) b11

theorem d5491 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b213 : ¬ v 213 := u12x0 (d5486 v h) b62 (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b341 : v 341 := u10x0 (d5488 v h) b213 b62 b6 b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b2)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b136 : ¬ v 136 := u8x0 (d5477 v h) b375 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b135 : ¬ v 135 := u8x0 (d5485 v h) b375 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b376 : v 376 := u5x0 (d5452 v h) b212 b214 b213 b7
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b58 : v 58 := u16x0 (d5490 v h) b154 b153 (neg2 b244) (neg2 b173) (neg2 b137) (neg2 b341) b213 b62 (neg2 b27) b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b2)
  have b211 : ¬ v 211 := u2x0 h.g12.c1060 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b210 : v 210 := u6x1 h.g12.c1070 b7 b211 b212 b213 b214
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b57 : ¬ v 57 := u2x1 h.g12.c1058 (neg2 b210)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b61 : ¬ v 61 := u2x1 h.g7.c592 b57
  have b65 : ¬ v 65 := u2x1 h.g7.c596 b57
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b577 : ¬ v 577 := u3x0 h.g35.c3066 (neg2 b275) b17
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b578 : v 578 := u5x4 h.g34.c3040 (neg2 b93) b575 b576 b577
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b31 : ¬ v 31 := u4x1 (d4889 v h) (neg2 b446) (neg2 b578) (neg2 b27)
  exact u3x3 h.g28.c2448 (neg2 b478) (neg2 b359) b31

theorem d5492 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 508 ∨ ¬ v 78 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b299 : ¬ v 299 := u3x1 h.g35.c3111 (neg2 b581) b29
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d5493 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 78 ∨ v 31 ∨ ¬ v 94 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b581 : ¬ v 581 := u6x0 (d5492 v h) b508 (neg2 b78) b26 b29 b10
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5494 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 31 ∨ ¬ v 94 ∨ v 478 ∨ v 6 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b476 : ¬ v 476 := u7x0 (d5493 v h) (neg2 b78) b31 (neg2 b94) b26 b29 b10
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51) (neg2 b53)

theorem d5495 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 376 ∨ v 136 ∨ v 31 ∨ ¬ v 13 ∨ ¬ v 94 ∨ v 478 ∨ v 209 ∨ v 6 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b476 : ¬ v 476 := u7x0 (d5493 v h) (neg2 b78) b31 (neg2 b94) b26 b29 b10
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b14 : v 14 := u11x7 (d5350 v h) b281 b209 b170 (neg2 b78) b31 b26 b136 (neg2 b13) b6 (neg2 b5)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b580 : v 580 := u9x1 (d5423 v h) (neg2 b329) b476 (neg2 b14) (neg2 b94) b579 b475 b26 (neg2 b8)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b63 : ¬ v 63 := u3x1 h.g35.c3103 (neg2 b580) b29
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  exact u2x2 h.g29.c2551 (neg2 b508) b63

theorem d5496 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 400 ∨ v 544 ∨ v 399 ∨ v 391 ∨ v 575 ∨ v 543 ∨ v 576 ∨ v 11 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 392 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b400 : ¬ v 400 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b399 : ¬ v 399 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b577 : ¬ v 577 := u3x0 h.g35.c3066 (neg2 b275) b17
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b578 : v 578 := u5x4 h.g34.c3040 (neg2 b93) b575 b576 b577
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b22 : v 22 := u3x2 h.g35.c3079 (neg2 b578) (neg2 b353)
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b401 : v 401 := u5x3 h.g24.c2126 b11 b399 b400 b402
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b46 : v 46 := u2x1 h.g24.c2122 (neg2 b401)
  exact u4x4 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b44) (neg2 b46)

theorem d5497 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 543 ∨ v 576 ∨ v 446 ∨ v 445 ∨ v 11 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 62 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b374 : ¬ v 374 := u15x0 (d5496 v h) b400 b544 b399 b391 b575 b543 b576 b11 b17 (neg2 b20) (neg2 b93) (neg2 b85) b392 b7
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b275 : ¬ v 275 := u3x1 h.g35.c3066 (neg2 b577) b17
  have b305 : v 305 := u2x1 h.g31.c2727 (neg2 b545)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b22 : v 22 := u3x2 h.g35.c3071 (neg2 b577) (neg2 b305)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  exact u4x4 h.g4.c412 (neg2 b20) (neg2 b22) (neg2 b52) (neg2 b54)

theorem d5498 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 545 ∨ v 577 ∨ v 513 ∨ v 192 ∨ v 543 ∨ v 576 ∨ v 512 ∨ v 446 ∨ v 445 ∨ v 35 ∨ v 17 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 194 ∨ v 190 ∨ v 6 ∨ v 10 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b545 : ¬ v 545 := fun z => rejected (Or.inr (Or.inl z))
  have b577 : ¬ v 577 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b512 : ¬ v 512 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b511 : ¬ v 511 := u2x0 h.g29.c2577 (neg2 b371)
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b443 : ¬ v 443 := u3x0 h.g26.c2292 (neg2 b371) b17
  have b578 : v 578 := u5x4 h.g34.c3040 (neg2 b93) b575 b576 b577
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b347 : ¬ v 347 := u3x1 h.g31.c2740 (neg2 b546) b10
  have b14 : v 14 := u3x2 h.g31.c2741 (neg2 b546) (neg2 b359)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  exact u5x5 h.g29.c2586 b33 b511 b512 b513 b514

theorem d5499 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 381 ∨ ¬ v 376 ∨ ¬ v 13 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x2 h.g26.c2293 (neg2 b443) (neg2 b376)
  have b23 : v 23 := u3x2 h.g26.c2297 (neg2 b443) (neg2 b381)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d5500 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 304 ∨ v 352 ∨ v 507 ∨ ¬ v 61 ∨ v 35 ∨ v 302 ∨ v 350 ∨ v 351 ∨ v 303 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u2x1 h.g23.c2038 (neg2 b372)
  have b83 : ¬ v 83 := u2x1 h.g23.c2039 (neg2 b372)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  exact u12x12 (d5092 v h) (neg2 b61) b301 b349 b304 b352 b35 b351 b303 b302 b350 b507 b29

theorem d5501 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 371 ∨ v 192 ∨ v 543 ∨ v 576 ∨ v 512 ∨ v 446 ∨ v 445 ∨ v 35 ∨ v 11 ∨ v 17 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 194 ∨ v 190 ∨ v 6 ∨ v 10 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b371 : v 371 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b512 : ¬ v 512 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b446 : ¬ v 446 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b577 : ¬ v 577 := u3x0 h.g35.c3066 (neg2 b275) b17
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  exact u19x19 (d5498 v h) (neg2 b371) b545 b577 b513 b192 b543 b576 b512 b446 b445 b35 b17 (neg2 b93) (neg2 b85) b194 b190 b6 b10 (neg2 b3)

theorem d5502 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 35 ∨ v 11 ∨ ¬ v 376 ∨ v 17 ∨ ¬ v 173 ∨ ¬ v 137 ∨ ¬ v 102 ∨ v 31 ∨ v 351 ∨ v 303 ∨ ¬ v 13 ∨ ¬ v 62 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b208 : v 208 := u3x1 (d5354 v h) (neg2 b173) b209
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b445 : ¬ v 445 := u4x2 h.g41.c3851 (neg2 b173) (neg2 b208) (neg2 b476)
  have b446 : ¬ v 446 := u4x2 h.g41.c3852 (neg2 b173) (neg2 b208) (neg2 b476)
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b512 : ¬ v 512 := u2x0 h.g29.c2578 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b58 : ¬ v 58 := u13x0 (d5497 v h) b543 b576 b446 b445 b11 b17 (neg2 b20) (neg2 b93) (neg2 b85) (neg2 b62) b6 b7
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b443 : ¬ v 443 := u5x0 (d5499 v h) (neg2 b381) (neg2 b376) (neg2 b13) (neg2 b2)
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b372 : ¬ v 372 := u11x0 (d5500 v h) b304 b352 b507 (neg2 b61) b35 b302 b350 b351 b303 b29
  have b374 : ¬ v 374 := u18x0 (d5501 v h) (neg2 b371) b192 b543 b576 b512 b446 b445 b35 b11 b17 (neg2 b93) (neg2 b85) b194 b190 b6 b10 (neg2 b3)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  have b413 : ¬ v 413 := u4x3 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b375)
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b299 : ¬ v 299 := u3x1 h.g31.c2732 (neg2 b545) b10
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  exact u5x5 h.g30.c2597 b34 b515 b516 b517 b518

theorem d5503 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 253 ∨ v 35 ∨ v 156 ∨ ¬ v 376 ∨ v 17 ∨ v 158 ∨ ¬ v 20 ∨ ¬ v 137 ∨ ¬ v 102 ∨ v 113 ∨ v 351 ∨ v 303 ∨ ¬ v 13 ∨ ¬ v 62 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b302 : ¬ v 302 := u3x0 h.g17.c1494 (neg2 b85) b10
  have b350 : ¬ v 350 := u3x0 h.g21.c1866 (neg2 b85) b10
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b110 : ¬ v 110 := u2x0 h.g7.c658 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g23.c2033 (neg2 b372)
  have b79 : ¬ v 79 := u2x1 h.g23.c2035 (neg2 b372)
  have b81 : ¬ v 81 := u2x1 h.g23.c2037 (neg2 b372)
  have b82 : ¬ v 82 := u2x1 h.g23.c2038 (neg2 b372)
  have b83 : ¬ v 83 := u2x1 h.g23.c2039 (neg2 b372)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b111 : ¬ v 111 := u2x0 h.g7.c659 b58
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b112 : v 112 := u6x3 h.g7.c670 b17 b110 b111 b113 b114
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b157 : v 157 := u6x3 h.g9.c836 b34 b155 b156 b158 b159
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b508 : v 508 := u12x11 (d5078 v h) (neg2 b74) b304 b352 b351 b303 b302 b350 b29 b349 b301 b507
  have b36 : ¬ v 36 := u4x2 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b38)
  exact u3x3 h.g29.c2556 (neg2 b508) (neg2 b62) b36

theorem d5504 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 293 ∨ ¬ v 173 ∨ ¬ v 137 ∨ ¬ v 244 ∨ ¬ v 13 ∨ ¬ v 62 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b45 : ¬ v 45 := u4x2 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b47)
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b103 : ¬ v 103 := u3x1 h.g13.c1193 (neg2 b244) b45
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b296 : ¬ v 296 := u2x0 h.g16.c1447 b89
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  exact u6x6 h.g16.c1423 (neg2 b293) b294 b295 b296 b297 b298

theorem d5505 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 501 ∨ v 578 ∨ v 577 ∨ ¬ v 93 ∨ v 31 ∨ v 502 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b501 : ¬ v 501 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b577 : ¬ v 577 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b502 : ¬ v 502 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b499 : ¬ v 499 := u2x0 h.g28.c2506 (neg2 b381)
  have b576 : v 576 := u5x2 h.g34.c3040 (neg2 b93) b575 b577 b578
  have b500 : v 500 := u5x2 h.g29.c2515 b31 b499 b501 b502
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  exact u2x2 h.g28.c2508 (neg2 b500) (neg2 b65)

theorem d5506 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 213 ∨ v 341 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b62 : v 62 := u11x0 (d5491 v h) (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b136 : ¬ v 136 := u10x0 (d5494 v h) b31 (neg2 b94) b478 b6 b26 b29 b10 (neg2 b9) (neg2 b5)
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b113 : ¬ v 113 := u2x0 h.g7.c664 b91
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b502 : ¬ v 502 := u2x0 h.g29.c2512 b341
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b78 : ¬ v 78 := u14x0 (d5495 v h) (neg2 b376) b136 b31 (neg2 b13) (neg2 b94) b478 b209 b6 b26 b29 b10 (neg2 b8) (neg2 b5)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b35 : ¬ v 35 := u9x0 (d5471 v h) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b476 : ¬ v 476 := u21x0 (d5502 v h) b35 b11 (neg2 b376) b17 (neg2 b173) (neg2 b137) (neg2 b102) b31 b351 b303 (neg2 b13) (neg2 b62) b6 b7 b26 b29 b10 (neg2 b9) (neg2 b3) (neg2 b2)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b311 : ¬ v 311 := u3x1 h.g28.c2440 (neg2 b477) b31
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b577 : ¬ v 577 := u2x0 h.g35.c3065 b311
  have b581 : ¬ v 581 := u2x0 h.g35.c3106 b311
  have b372 : ¬ v 372 := u20x0 (d5503 v h) b253 b35 b156 (neg2 b376) b17 b158 (neg2 b20) (neg2 b137) (neg2 b102) b113 b351 b303 (neg2 b13) (neg2 b62) b29 b10 (neg2 b9) (neg2 b8) (neg2 b2)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b353 : ¬ v 353 := u3x1 h.g23.c2069 (neg2 b375) b11
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b542 : ¬ v 542 := u2x0 h.g31.c2694 b353
  have b47 : ¬ v 47 := u10x0 (d5504 v h) (neg2 b293) (neg2 b173) (neg2 b137) (neg2 b244) (neg2 b13) (neg2 b62) (neg2 b9) (neg2 b5) (neg2 b2)
  have b501 : ¬ v 501 := u2x0 h.g28.c2511 b47
  have b58 : ¬ v 58 := u7x0 (d5505 v h) b501 b578 b577 (neg2 b93) b31 b502
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u4x3 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b375)
  have b412 : ¬ v 412 := u4x3 h.g40.c3563 (neg2 b69) (neg2 b137) (neg2 b375)
  have b539 : v 539 := u5x1 h.g30.c2661 (neg2 b84) b540 b541 b542
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b499 : ¬ v 499 := u2x0 h.g28.c2505 b378
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b500 : v 500 := u5x2 h.g29.c2515 b31 b499 b501 b502
  have b580 : v 580 := u5x2 h.g35.c3081 (neg2 b94) b579 b581 b582
  have b65 : ¬ v 65 := u2x1 h.g28.c2508 (neg2 b500)
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d5507 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 341 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b62 : v 62 := u11x0 (d5491 v h) (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b136 : ¬ v 136 := u10x0 (d5494 v h) b31 (neg2 b94) b478 b6 b26 b29 b10 (neg2 b9) (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b376 : ¬ v 376 := u13x0 (d5506 v h) (neg2 b213) b341 (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b78 : ¬ v 78 := u2x1 h.g24.c2151 b376
  have b484 : ¬ v 484 := u2x0 h.g28.c2464 (neg2 b60)
  have b476 : ¬ v 476 := u3x0 h.g27.c2428 (neg2 b60) b26
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b378 : ¬ v 378 := u13x3 (d5475 v h) b376 b78 (neg2 b213) (neg2 b27) b6 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b483 : ¬ v 483 := u2x0 h.g28.c2461 b378
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  have b103 : ¬ v 103 := u3x1 h.g13.c1193 (neg2 b244) b45
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b298 : ¬ v 298 := u2x0 h.g16.c1461 b103
  exact u6x6 h.g16.c1423 (neg2 b293) b294 b295 b296 b297 b298

theorem d5517 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 136 ∨ v 6 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b422 : v 422 := u5x4 h.g25.c2219 b6 b419 b420 b421
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51) (neg2 b53)

theorem d5519 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ v 508 ∨ v 507 ∨ v 412 ∨ v 411 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b554 : v 554 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b329 : ¬ v 329 := u3x1 h.g32.c2819 (neg2 b554) b26
  have b347 : ¬ v 347 := u3x1 h.g32.c2822 (neg2 b554) b29
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5520 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 554 ∨ ¬ v 476 ∨ v 553 ∨ v 551 ∨ ¬ v 27 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b553 : ¬ v 553 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b552 : v 552 := u5x2 h.g32.c2784 (neg2 b87) b551 b553 b554
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  exact u3x3 h.g28.c2431 (neg2 b476) (neg2 b64) b30

theorem d5521 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 213 ∨ v 478 ∨ ¬ v 62 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : ¬ v 478 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b607 : ¬ v 607 := u2x0 h.g38.c3381 (neg2 b78)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b553 : ¬ v 553 := u3x0 h.g32.c2811 (neg2 b281) b26
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b609 : ¬ v 609 := u3x0 h.g38.c3405 (neg2 b281) b26
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b554 : ¬ v 554 := u8x0 (d5519 v h) b508 b507 b412 b411 b26 b29 b10
  have b212 : ¬ v 212 := u7x0 (d5520 v h) b554 (neg2 b476) b553 b551 (neg2 b27) (neg2 b5)
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b610 : v 610 := u5x4 h.g38.c3378 (neg2 b101) b607 b608 b609
  have b347 : ¬ v 347 := u3x1 h.g38.c3416 (neg2 b610) b29
  have b329 : ¬ v 329 := u3x1 h.g38.c3413 (neg2 b610) b26
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d5522 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b62 : v 62 := u11x0 (d5491 v h) (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b213 : ¬ v 213 := u12x0 (d5507 v h) b341 (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u12x0 (d5521 v h) b213 b478 (neg2 b62) (neg2 b27) b6 b7 b26 b29 b10 (neg2 b9) (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b376 : v 376 := u5x0 (d5452 v h) b212 b214 b213 b7
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b151 : ¬ v 151 := u2x0 h.g9.c812 (neg2 b80)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b476 : ¬ v 476 := u2x0 h.g27.c2426 (neg2 b80)
  have b539 : ¬ v 539 := u2x0 h.g30.c2666 (neg2 b80)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b542 : v 542 := u5x4 h.g30.c2661 (neg2 b84) b539 b540 b541
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  exact u3x3 h.g23.c2069 (neg2 b375) (neg2 b353) b11

theorem d5523 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 136 ∨ v 6 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b419 : ¬ v 419 := u2x0 h.g25.c2210 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b420 : ¬ v 420 := u2x0 h.g25.c2211 b60
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : v 421 := u5x3 h.g25.c2219 b6 b419 b420 b422
  have b429 : v 429 := u5x3 h.g25.c2241 b10 b427 b428 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43) (neg2 b45)

theorem d5524 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 62 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b213 : v 213 := u12x1 (d5521 v h) (neg2 b136) b478 (neg2 b62) (neg2 b27) b6 b7 b26 b29 b10 (neg2 b9) (neg2 b5)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b31 : v 31 := u7x2 (d5493 v h) (neg2 b476) (neg2 b78) (neg2 b94) b26 b29 b10
  exact u4x4 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27) (neg2 b31)

theorem d5525 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 44 ∨ v 427 ∨ v 523 ∨ v 289 ∨ v 337 ∨ v 579 ∨ v 507 ∨ v 443 ∨ v 412 ∨ v 411 ∨ ¬ v 102 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 341 ∨ v 524 ∨ v 336 ∨ v 288 ∨ ¬ v 27 ∨ v 6 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b523 : ¬ v 523 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b524 : ¬ v 524 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b428 : ¬ v 428 := u2x0 h.g25.c2234 (neg2 b63)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b429 : v 429 := u5x3 h.g25.c2241 b10 b427 b428 b430
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b28 : v 28 := u3x2 h.g35.c3118 (neg2 b582) (neg2 b341)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b19 : ¬ v 19 := u4x0 h.g3.c322 (neg2 b20) (neg2 b27) (neg2 b28)
  have b35 : ¬ v 35 := u4x2 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b36)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u12x12 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b444 b6

theorem d5526 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 214 ∨ ¬ v 102 ∨ ¬ v 94 ∨ v 212 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 341 ∨ v 210 ∨ v 373 ∨ v 524 ∨ v 392 ∨ v 336 ∨ v 288 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b524 : ¬ v 524 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b478 : ¬ v 478 := u25x0 (d5525 v h) (neg2 b44) b427 b523 b289 b337 b579 b507 b443 b412 b411 (neg2 b102) (neg2 b94) (neg2 b20) (neg2 b93) (neg2 b85) (neg2 b341) b524 b336 b288 (neg2 b27) b6 b26 b29 b10
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b31 : v 31 := u7x2 (d5493 v h) (neg2 b476) (neg2 b78) (neg2 b94) b26 b29 b10
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d5527 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b62 : v 62 := u11x0 (d5491 v h) (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b524 : ¬ v 524 := u2x0 h.g30.c2612 (neg2 b62)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b341 : v 341 := u11x0 (d5522 v h) (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b136 : ¬ v 136 := u10x0 (d5524 v h) (neg2 b62) (neg2 b27) b6 b7 b26 b29 b10 (neg2 b9) (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b208 : v 208 := u3x1 (d5354 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b78 : ¬ v 78 := u22x0 (d5526 v h) b214 (neg2 b102) (neg2 b94) b212 (neg2 b20) (neg2 b93) (neg2 b85) (neg2 b341) b210 b373 b524 b392 b336 b288 (neg2 b27) b6 b7 b26 b29 b10 (neg2 b5)
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b213 : v 213 := u5x3 (d5452 v h) b376 b212 b214 b7
  exact u13x13 (d5475 v h) b376 b78 (neg2 b213) (neg2 b378) (neg2 b27) b6 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)

theorem d5528 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 11 ∨ ¬ v 137 ∨ v 375 ∨ v 542 ∨ v 540 ∨ v 373 ∨ v 67 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b58 : ¬ v 58 := u2x1 h.g23.c2033 (neg2 b372)
  have b380 : ¬ v 380 := u3x1 h.g23.c2044 (neg2 b372) b11
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  exact u2x2 h.g7.c622 (neg2 b69) b84

theorem d5529 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 578 ∨ ¬ v 13 ∨ v 434 ∨ v 253 ∨ v 35 ∨ v 11 ∨ v 156 ∨ v 351 ∨ v 303 ∨ ¬ v 102 ∨ v 17 ∨ v 158 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 137 ∨ v 542 ∨ v 540 ∨ ¬ v 62 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b372 : v 372 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b371 : v 371 := u2x1 h.g23.c2032 (neg2 b372)
  have b58 : ¬ v 58 := u2x1 h.g23.c2033 (neg2 b372)
  have b380 : ¬ v 380 := u3x1 h.g23.c2044 (neg2 b372) b11
  have b376 : ¬ v 376 := u20x4 (d5503 v h) (neg2 b372) b253 b35 b156 b17 b158 (neg2 b20) (neg2 b137) (neg2 b102) b113 b351 b303 (neg2 b13) (neg2 b62) b29 b10 (neg2 b9) (neg2 b8) (neg2 b2)
  have b575 : ¬ v 575 := u3x0 h.g34.c3049 (neg2 b371) b17
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b539 : ¬ v 539 := u2x0 h.g30.c2662 b380
  have b431 : ¬ v 431 := u2x0 h.g25.c2242 b376
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b432 : ¬ v 432 := u2x0 h.g25.c2245 (neg2 b64)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  have b305 : v 305 := u2x1 h.g31.c2686 (neg2 b541)
  have b433 : ¬ v 433 := u2x0 h.g25.c2247 (neg2 b305)
  have b22 : v 22 := u6x0 (d4820 v h) (neg2 b305) b575 b578 (neg2 b64) (neg2 b93)
  have b12 : v 12 := u5x0 h.g25.c2252 b431 b432 b433 b434
  exact u4x4 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d5530 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 507 ∨ v 582 ∨ ¬ v 478 ∨ ¬ v 94 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b581 : ¬ v 581 := u3x0 h.g35.c3111 (neg2 b299) b29
  have b428 : v 428 := u5x2 h.g25.c2241 b10 b427 b429 b430
  have b580 : v 580 := u5x2 h.g35.c3081 (neg2 b94) b579 b581 b582
  have b60 : v 60 := u2x1 h.g25.c2233 (neg2 b428)
  exact u3x3 h.g35.c3100 (neg2 b580) (neg2 b60) b26

theorem d5531 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 63 ∨ v 582 ∨ v 430 ∨ ¬ v 94 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b428 : ¬ v 428 := u2x0 h.g25.c2234 (neg2 b63)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b581 : ¬ v 581 := u3x0 h.g35.c3111 (neg2 b299) b29
  have b427 : v 427 := u5x1 h.g25.c2241 b10 b428 b429 b430
  have b579 : v 579 := u5x1 h.g35.c3081 (neg2 b94) b580 b581 b582
  have b376 : v 376 := u2x1 h.g25.c2231 (neg2 b427)
  exact u3x3 h.g35.c3091 (neg2 b579) (neg2 b376) b26

theorem d5532 (v : Nat → Prop) (h : Inputs v) : v 507 ∨ v 545 ∨ v 449 ∨ v 582 ∨ ¬ v 478 ∨ v 35 ∨ v 17 ∨ ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 62 ∨ v 6 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : ¬ v 507 := fun z => rejected (Or.inl z)
  have b545 : ¬ v 545 := fun z => rejected (Or.inr (Or.inl z))
  have b449 : ¬ v 449 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b63 : v 63 := u8x0 (d5530 v h) b507 b582 (neg2 b478) (neg2 b94) b26 b29 b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b299 : ¬ v 299 := u8x0 (d5531 v h) (neg2 b63) b582 b430 (neg2 b94) b26 b29 b10
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b546 : v 546 := u5x4 h.g31.c2702 (neg2 b85) b543 b544 b545
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b450 : v 450 := u5x4 h.g26.c2334 b17 b447 b448 b449
  exact u2x2 h.g26.c2331 (neg2 b450) b335

theorem d5533 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 478 ∨ v 35 ∨ v 11 ∨ v 156 ∨ v 136 ∨ v 375 ∨ v 542 ∨ v 540 ∨ v 373 ∨ ¬ v 62 ∨ ¬ v 27 ∨ v 6 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u3x1 (d5354 v h) (neg2 b173) b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b190 : ¬ v 190 := u2x0 h.g11.c962 (neg2 b75)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b359 : ¬ v 359 := u3x1 h.g28.c2448 (neg2 b478) b31
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b372 : ¬ v 372 := u24x0 (d5529 v h) b578 (neg2 b13) b434 b253 b35 b11 b156 b351 b303 (neg2 b102) b17 b158 (neg2 b20) (neg2 b93) (neg2 b137) b542 b540 (neg2 b62) b29 b10 (neg2 b9) (neg2 b8) (neg2 b2)
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b577 : ¬ v 577 := u3x0 h.g35.c3066 (neg2 b275) b17
  have b545 : ¬ v 545 := u2x0 h.g31.c2727 b305
  have b79 : ¬ v 79 := u4x0 (d4724 v h) (neg2 b93) b577 b578
  have b191 : ¬ v 191 := u2x0 h.g11.c963 b79
  have b507 : v 507 := u16x0 (d5532 v h) b545 b449 b582 (neg2 b478) b35 b17 (neg2 b94) (neg2 b85) (neg2 b62) b6 b26 b29 b10 (neg2 b8) (neg2 b3)
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b412 : ¬ v 412 := u7x3 (d4709 v h) (neg2 b173) b138 b68 b136 (neg2 b374) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b193 : v 193 := u6x4 h.g11.c974 b35 b190 b191 b192 b194
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b580 : v 580 := u5x2 h.g35.c3081 (neg2 b94) b579 b581 b582
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b60 : ¬ v 60 := u3x1 h.g35.c3100 (neg2 b580) b26
  have b376 : ¬ v 376 := u3x1 h.g29.c2545 (neg2 b507) b34
  exact u2x2 h.g24.c2149 b376 b60

theorem d5534 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 11 ∨ ¬ v 137 ∨ v 375 ∨ v 542 ∨ v 540 ∨ v 373 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b211 : v 211 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b539 : ¬ v 539 := u2x0 h.g30.c2666 (neg2 b80)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b374 : v 374 := u4x2 h.g23.c2031 b372 b373 b375
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b541 : ¬ v 541 := u2x0 h.g31.c2686 b305
  exact u5x5 h.g30.c2661 (neg2 b84) b539 b540 b541 b542

theorem d5535 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b62 : v 62 := u11x0 (d5491 v h) (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b524 : ¬ v 524 := u2x0 h.g30.c2612 (neg2 b62)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b171 : ¬ v 171 := u3x0 (d5020 v h) b135 b6
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b155 : ¬ v 155 := u2x0 h.g9.c824 (neg2 b75)
  have b241 : ¬ v 241 := u3x0 (d4228 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b341 : v 341 := u11x0 (d5522 v h) (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b136 : ¬ v 136 := u10x0 (d5524 v h) (neg2 b62) (neg2 b27) b6 b7 b26 b29 b10 (neg2 b9) (neg2 b5)
  have b137 : v 137 := u4x1 (d5085 v h) b136 b135 b6
  have b173 : v 173 := u6x0 (d5002 v h) b136 b135 b171 b170 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b208 : v 208 := u3x1 (d5354 v h) (neg2 b173) b209
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b78 : ¬ v 78 := u22x0 (d5526 v h) b214 (neg2 b102) (neg2 b94) b212 (neg2 b20) (neg2 b93) (neg2 b85) (neg2 b341) b210 b373 b524 b392 b336 b288 (neg2 b27) b6 b7 b26 b29 b10 (neg2 b5)
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b156 : ¬ v 156 := u2x0 h.g9.c825 b78
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b35 : ¬ v 35 := u9x0 (d5471 v h) b155 (neg2 b30) b158 b159 b156 (neg2 b27) (neg2 b5) (neg2 b2)
  have b475 : ¬ v 475 := u11x0 (d5527 v h) (neg2 b27) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b293 : ¬ v 293 := u9x0 (d5528 v h) b11 (neg2 b137) b375 b542 b540 b373 b67 b7
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b211 : ¬ v 211 := u8x0 (d5534 v h) b11 (neg2 b137) b375 b542 b540 b373 b67
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b478 : ¬ v 478 := u20x1 (d5533 v h) (neg2 b13) b35 b11 b156 b136 b375 b542 b540 b373 (neg2 b62) (neg2 b27) b6 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b376 : ¬ v 376 := u21x3 (d5502 v h) (neg2 b476) b35 b11 b17 (neg2 b173) (neg2 b137) (neg2 b102) b31 b351 b303 (neg2 b13) (neg2 b62) b6 b7 b26 b29 b10 (neg2 b9) (neg2 b3) (neg2 b2)
  exact u2x2 h.g24.c2149 b376 b60

theorem d5536 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 27 ∨ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b240 : ¬ v 240 := u2x0 (d4977 v h) b170
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b62 : v 62 := u7x0 (d5440 v h) (neg2 b136) b26 b27 b7 (neg2 b5) (neg2 b2)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b171 : ¬ v 171 := u3x0 h.g10.c893 (neg2 b78) b6
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b288 : ¬ v 288 := u2x0 h.g16.c1383 (neg2 b62)
  have b336 : ¬ v 336 := u2x0 h.g20.c1755 (neg2 b62)
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b477 : ¬ v 477 := u3x0 h.g28.c2436 (neg2 b281) b26
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b478 : ¬ v 478 := u3x0 h.g28.c2444 (neg2 b329) b26
  have b451 : ¬ v 451 := u2x0 h.g26.c2336 (neg2 b376)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b207 : ¬ v 207 := u4x0 (d4957 v h) b170 b171 b27
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b173 : ¬ v 173 := u3x0 (d5226 v h) b27 b209
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b452 : ¬ v 452 := u2x0 h.g26.c2337 b61
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b18 : v 18 := u5x0 h.g26.c2345 b451 b452 b453 b454
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d5537 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 6 ∨ ¬ v 2 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u10x0 (d5536 v h) b27 b6 b7 b26 b29 b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b135 : v 135 := u5x0 (d5382 v h) b27 b29 b136 b6
  have b62 : ¬ v 62 := u2x1 h.g8.c741 (neg2 b135)
  have b341 : v 341 := u7x0 (d5446 v h) (neg2 b135) b62 b26 b27 (neg2 b5) (neg2 b2)
  have b375 : v 375 := u8x1 (d5485 v h) (neg2 b135) b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  exact u3x3 h.g23.c2067 (neg2 b375) (neg2 b341) b7

theorem d5538 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b27 : ¬ v 27 := u10x0 (d5535 v h) b6 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u9x9 (d5537 v h) b27 b6 (neg2 b2) b7 b26 b29 b10 (neg2 b9) (neg2 b5)

theorem d5539 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 136 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b375 : v 375 := u8x1 (d5477 v h) (neg2 b136) b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b341 : v 341 := u7x1 (d5469 v h) (neg2 b78) b62 b26 b29 (neg2 b9) (neg2 b2)
  exact u3x3 h.g23.c2067 (neg2 b375) (neg2 b341) b7

theorem d5540 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 580 ∨ v 552 ∨ v 209 ∨ v 391 ∨ v 206 ∨ v 392 ∨ v 579 ∨ v 551 ∨ v 205 ∨ v 28 ∨ v 25 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b553 : ¬ v 553 := u3x0 h.g32.c2813 (neg2 b293) b28
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d5541 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ v 508 ∨ ¬ v 78 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5542 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 580 ∨ v 552 ∨ v 209 ∨ v 206 ∨ v 205 ∨ ¬ v 78 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b581 : ¬ v 581 := u6x0 (d5492 v h) b508 (neg2 b78) b26 b29 b10
  have b554 : ¬ v 554 := u8x0 (d5519 v h) b508 b507 b412 b411 b26 b29 b10
  have b582 : ¬ v 582 := u6x0 (d5541 v h) b508 (neg2 b78) b26 b29 b10
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  have b299 : ¬ v 299 := u3x1 h.g32.c2814 (neg2 b553) b29
  have b281 : ¬ v 281 := u3x1 h.g32.c2811 (neg2 b553) b26
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d5543 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 28 ∨ v 25 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b170 : ¬ v 170 := u2x1 h.g40.c3710 (neg2 b136)
  have b205 : ¬ v 205 := u2x1 h.g41.c3750 (neg2 b136)
  have b240 : ¬ v 240 := u2x1 h.g41.c3790 (neg2 b136)
  have b59 : ¬ v 59 := u2x0 (d5409 v h) (neg2 b136)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b392 : ¬ v 392 := u2x0 h.g23.c2096 b59
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b62 : v 62 := u7x0 (d5539 v h) (neg2 b136) b7 b26 b29 (neg2 b9) (neg2 b2)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b293 : ¬ v 293 := u13x0 (d5540 v h) b580 b552 b209 b391 b206 b392 b579 b551 b205 b28 b25 b7
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b508 : v 508 := u10x0 (d5542 v h) b580 b552 b209 b206 b205 (neg2 b78) b26 b29 b10
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b492 : ¬ v 492 := u2x0 h.g28.c2486 (neg2 b63)
  have b494 : v 494 := u5x4 h.g28.c2493 b29 b491 b492 b493
  have b341 : v 341 := u2x1 h.g28.c2490 (neg2 b494)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b554 : ¬ v 554 := u3x0 h.g32.c2821 (neg2 b341) b28
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b581 : ¬ v 581 := u3x0 h.g35.c3107 (neg2 b275) b25
  have b553 : ¬ v 553 := u3x0 h.g32.c2810 (neg2 b275) b25
  have b94 : ¬ v 94 := u5x0 h.g35.c3081 b579 b580 b581 b582
  have b87 : ¬ v 87 := u5x0 h.g32.c2784 b551 b552 b553 b554
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u5x5 h.g11.c1012 b205 b206 b207 b208 b209

theorem d5544 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 94 ∨ ¬ v 341 ∨ ¬ v 378 ∨ v 28 ∨ v 25 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b580 : v 580 := u5x2 h.g35.c3081 (neg2 b94) b579 b581 b582
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  exact u3x3 h.g35.c3099 (neg2 b580) (neg2 b59) b25

theorem d5545 (v : Nat → Prop) (h : Inputs v) : v 293 ∨ ¬ v 78 ∨ v 62 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : ¬ v 293 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b376 : v 376 := u2x0 h.g24.c2151 (neg2 b78)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b494 : v 494 := u5x4 h.g28.c2493 b29 b491 b492 b493
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  exact u4x4 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50) (neg2 b53)

theorem d5546 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 62 ∨ v 1 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b341 : v 341 := u7x1 (d5469 v h) (neg2 b78) b62 b26 b29 (neg2 b9) (neg2 b2)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b293 : v 293 := u7x0 (d5545 v h) (neg2 b78) b62 b26 b29 (neg2 b9) (neg2 b2)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b597 : ¬ v 597 := u3x0 h.g37.c3284 (neg2 b293) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b91 : ¬ v 91 := u5x0 h.g33.c2958 b567 b568 b569 b570
  have b98 : ¬ v 98 := u5x0 h.g37.c3255 b595 b596 b597 b598
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b71 : ¬ v 71 := u2x0 h.g7.c636 b98
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d5547 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 94 ∨ v 330 ∨ v 282 ∨ v 240 ∨ v 579 ∨ v 136 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b82 : ¬ v 82 := u2x1 h.g27.c2416 (neg2 b475)
  have b83 : ¬ v 83 := u2x1 h.g27.c2417 (neg2 b475)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b379 : ¬ v 379 := u3x1 h.g27.c2421 (neg2 b475) b29
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b135 : ¬ v 135 := u3x0 h.g8.c748 (neg2 b74) b26
  have b170 : ¬ v 170 := u2x0 h.g10.c877 (neg2 b60)
  have b312 : ¬ v 312 := u2x0 h.g17.c1562 (neg2 b60)
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b284 : ¬ v 284 := u3x0 h.g15.c1359 (neg2 b85) b4
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b39 : v 39 := u15x6 (d4986 v h) (neg2 b244) b313 b361 b360 b312 b211 b580 b210 b314 b362 b579 b29 b212 b7
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  exact u12x12 (d5172 v h) b26 b284 b332 b286 b334 (neg2 b94) b283 b331 b412 b411 b330 b282

theorem d5548 (v : Nat → Prop) (h : Inputs v) : v 491 ∨ v 294 ∨ v 210 ∨ v 581 ∨ ¬ v 293 ∨ v 494 ∨ v 486 ∨ v 297 ∨ ¬ v 94 ∨ v 240 ∨ v 579 ∨ v 62 ∨ v 136 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b491 : ¬ v 491 := fun z => rejected (Or.inl z)
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b483 : v 483 := u9x4 (d5394 v h) b62 b494 b486 b491 b26 b29 (neg2 b9) (neg2 b2)
  have b493 : v 493 := u5x3 h.g28.c2493 b29 b491 b492 b494
  have b376 : ¬ v 376 := u2x1 h.g28.c2462 (neg2 b483)
  have b45 : v 45 := u2x1 h.g28.c2489 (neg2 b493)
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b79 : ¬ v 79 := u2x1 h.g24.c2152 b376
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b135 : ¬ v 135 := u2x0 h.g8.c739 (neg2 b60)
  have b170 : ¬ v 170 := u2x0 h.g10.c877 (neg2 b60)
  have b360 : ¬ v 360 := u2x0 h.g22.c1934 (neg2 b60)
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b296 : ¬ v 296 := u2x0 h.g16.c1447 b89
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b298 : v 298 := u6x5 h.g16.c1423 (neg2 b293) b294 b295 b296 b297
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b103 : v 103 := u2x1 h.g16.c1461 (neg2 b298)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  have b362 : ¬ v 362 := u3x0 h.g22.c1957 (neg2 b85) b14
  have b364 : ¬ v 364 := u3x0 h.g22.c1976 (neg2 b103) b47
  exact u5x5 (d4240 v h) b362 (neg2 b359) b364 b361 b360

theorem d5549 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 475 ∨ ¬ v 94 ∨ v 240 ∨ v 62 ∨ v 136 ∨ v 28 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b57 : v 57 := u8x0 (d5427 v h) b413 b62 b26 b29 b7 (neg2 b9) (neg2 b2)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b491 : v 491 := u20x0 (d5548 v h) b294 b210 b581 (neg2 b293) b494 b486 b297 (neg2 b94) b240 b579 b62 b136 (neg2 b6) b7 b26 b29 (neg2 b9) (neg2 b5) (neg2 b2)
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b135 : ¬ v 135 := u2x0 h.g8.c742 (neg2 b63)
  have b170 : ¬ v 170 := u2x0 h.g10.c880 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b428 : ¬ v 428 := u2x0 h.g25.c2234 (neg2 b63)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b483 : v 483 := u12x0 (d5470 v h) (neg2 b137) b294 (neg2 b244) b297 b341 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b376 : ¬ v 376 := u2x1 h.g28.c2462 (neg2 b483)
  have b427 : v 427 := u5x1 h.g25.c2241 b10 b428 b429 b430
  exact u2x2 h.g25.c2231 (neg2 b427) b376

theorem d5550 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 214 ∨ ¬ v 137 ∨ v 342 ∨ v 67 ∨ v 211 ∨ ¬ v 478 ∨ v 493 ∨ v 582 ∨ ¬ v 341 ∨ v 345 ∨ ¬ v 94 ∨ v 579 ∨ v 492 ∨ ¬ v 378 ∨ v 25 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b492 : ¬ v 492 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b507 : v 507 := u8x1 (d5530 v h) b63 b582 (neg2 b478) (neg2 b94) b26 b29 b10
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b36 : v 36 := u3x2 h.g29.c2547 (neg2 b507) (neg2 b378)
  have b494 : v 494 := u5x4 h.g28.c2493 b29 b491 b492 b493
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b53 : v 53 := u2x1 h.g28.c2492 (neg2 b494)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b377 : ¬ v 377 := u3x1 h.g29.c2546 (neg2 b507) b35
  have b371 : ¬ v 371 := u3x1 h.g29.c2544 (neg2 b507) b33
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b580 : ¬ v 580 := u3x0 h.g35.c3099 (neg2 b59) b25
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b55 : ¬ v 55 := u4x3 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53)
  have b346 : v 346 := u6x5 h.g20.c1795 (neg2 b341) b342 b343 b344 b345
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b314 : ¬ v 314 := u3x0 h.g18.c1585 (neg2 b85) b14
  have b104 : v 104 := u2x1 h.g20.c1833 (neg2 b346)
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b316 : ¬ v 316 := u3x0 h.g18.c1604 (neg2 b104) b55
  exact u5x5 (d4237 v h) b314 (neg2 b311) b312 b316 b313

theorem d5551 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 62 ∨ ¬ v 27 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b78 : ¬ v 78 := u8x0 (d5546 v h) b62 b1 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b372 : ¬ v 372 := u3x0 h.g23.c2042 (neg2 b378) b7
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b136 : ¬ v 136 := u9x0 (d5543 v h) b28 b25 b7 b26 b29 b10 (neg2 b9) (neg2 b2)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b475 : ¬ v 475 := u14x0 (d5547 v h) (neg2 b94) b330 b282 b240 b579 b136 (neg2 b6) b7 b26 b29 b10 (neg2 b5) (neg2 b2)
  have b341 : v 341 := u15x0 (d5549 v h) b475 (neg2 b94) b240 b62 b136 b28 (neg2 b6) b7 b26 b29 b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b293 : ¬ v 293 := u7x0 (d5544 v h) (neg2 b94) (neg2 b341) (neg2 b378) b28 b25 b7
  have b135 : ¬ v 135 := u8x0 (d5485 v h) b375 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b80 : ¬ v 80 := u7x1 (d5428 v h) b293 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b342 : ¬ v 342 := u3x0 h.g20.c1808 (neg2 b74) b28
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b63 : v 63 := u25x0 (d5550 v h) b214 (neg2 b137) b342 b67 b211 (neg2 b478) b493 b582 (neg2 b341) b345 (neg2 b94) b579 b492 (neg2 b378) b25 (neg2 b6) b7 b26 b29 b10 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b411 : v 411 := u4x0 h.g24.c2157 b412 b413 b414
  have b373 : v 373 := u4x1 h.g23.c2031 b372 b374 b375
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  exact u2x2 h.g30.c2653 b380 b64

theorem d5552 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 208 ∨ v 240 ∨ v 25 ∨ v 7 ∨ v 26 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b81 : ¬ v 81 := u2x1 h.g27.c2415 (neg2 b475)
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b371 : ¬ v 371 := u3x1 h.g27.c2418 (neg2 b475) b25
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b59 : v 59 := u2x1 h.g22.c2023 b371
  have b205 : ¬ v 205 := u3x0 h.g11.c1022 (neg2 b57) b7
  have b170 : ¬ v 170 := u2x0 h.g10.c877 (neg2 b60)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u4x0 (d4161 v h) b209 b208 b205
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  exact u3x3 h.g7.c625 (neg2 b69) (neg2 b87) b25

theorem d5553 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 170 ∨ v 205 ∨ ¬ v 293 ∨ v 208 ∨ v 240 ∨ v 551 ∨ v 579 ∨ v 391 ∨ v 28 ∨ v 25 ∨ v 7 ∨ v 26 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b79 : ¬ v 79 := u2x1 h.g24.c2152 b376
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b552 : ¬ v 552 := u3x0 h.g32.c2803 (neg2 b60) b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u4x0 (d4161 v h) b209 b208 b205
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b392 : v 392 := u13x6 (d5540 v h) (neg2 b293) b580 b552 b209 b391 b206 b579 b551 b205 b28 b25 b7
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  exact u3x3 h.g7.c625 (neg2 b69) (neg2 b87) b25

theorem d5554 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ v 341 ∨ v 208 ∨ v 240 ∨ v 62 ∨ v 28 ∨ v 25 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : ¬ v 170 := fun z => rejected (Or.inl z)
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b475 : ¬ v 475 := u7x0 (d5552 v h) b208 b240 b25 b7 b26 b29
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b57 : v 57 := u8x0 (d5427 v h) b413 b62 b26 b29 b7 (neg2 b9) (neg2 b2)
  have b205 : ¬ v 205 := u3x0 h.g11.c1022 (neg2 b57) b7
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b551 : ¬ v 551 := u3x0 h.g32.c2796 (neg2 b378) b28
  have b579 : ¬ v 579 := u3x0 h.g35.c3093 (neg2 b378) b28
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b376 : v 376 := u14x0 (d5553 v h) b170 b205 (neg2 b293) b208 b240 b551 b579 b391 b28 b25 b7 b26 b29
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b491 : v 491 := u9x3 (d5394 v h) b62 b494 b486 b483 b26 b29 (neg2 b9) (neg2 b2)
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b80 : ¬ v 80 := u2x1 h.g29.c2531 b379
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b552 : ¬ v 552 := u3x0 h.g32.c2806 (neg2 b63) b29
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b242 : ¬ v 242 := u3x0 (d4235 v h) b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u4x0 (d4161 v h) b209 b208 b205
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b392 : v 392 := u13x6 (d5540 v h) (neg2 b293) b580 b552 b209 b391 b206 b579 b551 b205 b28 b25 b7
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b69 : v 69 := u3x1 (d4104 v h) (neg2 b59) (neg2 b172)
  exact u3x3 h.g7.c625 (neg2 b69) (neg2 b87) b25

theorem d5555 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 208 ∨ v 240 ∨ v 62 ∨ v 28 ∨ v 25 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b170 : v 170 := u12x0 (d5554 v h) b341 b208 b240 b62 b28 b25 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b60 : ¬ v 60 := u2x1 h.g10.c877 (neg2 b170)
  have b63 : ¬ v 63 := u2x1 h.g10.c880 (neg2 b170)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b491 : ¬ v 491 := u2x0 h.g28.c2484 (neg2 b379)
  exact u9x9 (d5394 v h) b62 b494 b486 b491 b483 b26 b29 (neg2 b9) (neg2 b2)

theorem d5556 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 570 ∨ v 598 ∨ v 542 ∨ v 394 ∨ v 595 ∨ v 539 ∨ v 567 ∨ v 391 ∨ v 1 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inl z))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b597 : ¬ v 597 := u3x0 h.g37.c3284 (neg2 b293) b7
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b569 : ¬ v 569 := u3x0 h.g34.c2987 (neg2 b293) b7
  have b392 : v 392 := u5x2 h.g23.c2104 b7 b391 b393 b394
  have b59 : v 59 := u2x1 h.g23.c2096 (neg2 b392)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b596 : ¬ v 596 := u3x0 h.g37.c3273 (neg2 b59) b1
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b91 : ¬ v 91 := u5x0 h.g33.c2958 b567 b568 b569 b570
  have b98 : ¬ v 98 := u5x0 h.g37.c3255 b595 b596 b597 b598
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b71 : ¬ v 71 := u2x0 h.g7.c636 b98
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d5557 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 242 ∨ v 67 ∨ v 206 ∨ v 208 ∨ v 240 ∨ v 25 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b58 : ¬ v 58 := u2x1 h.g24.c2150 b376
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b205 : ¬ v 205 := u2x0 h.g11.c1015 (neg2 b60)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b70 : ¬ v 70 := u2x0 h.g40.c3647 (neg2 b207)
  have b71 : ¬ v 71 := u2x0 h.g40.c3656 (neg2 b207)
  have b69 : ¬ v 69 := u3x0 h.g7.c625 (neg2 b87) b25
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d5558 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 27 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b78 : ¬ v 78 := u8x0 (d5546 v h) b62 b1 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b94 : ¬ v 94 := u11x0 (d5551 v h) b62 (neg2 b27) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b341 : v 341 := u11x0 (d5555 v h) b208 b240 b62 b28 b25 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b135 : ¬ v 135 := u8x0 (d5485 v h) b375 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b293 : ¬ v 293 := u11x0 (d5556 v h) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b80 : ¬ v 80 := u7x1 (d5428 v h) b293 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b67 : ¬ v 67 := u3x0 h.g7.c610 (neg2 b74) b25
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b376 : v 376 := u8x0 (d5557 v h) b242 b67 b206 b208 b240 b25 b29
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b486 : v 486 := u5x4 h.g28.c2471 b26 b483 b484 b485
  have b50 : v 50 := u2x1 h.g28.c2470 (neg2 b486)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b491 : v 491 := u5x1 h.g28.c2493 b29 b492 b493 b494
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b205 : ¬ v 205 := u2x0 h.g11.c1018 (neg2 b63)
  have b241 : ¬ v 241 := u2x0 h.g13.c1167 (neg2 b63)
  have b171 : ¬ v 171 := u2x0 h.g10.c890 b79
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b173 : ¬ v 173 := u4x0 (d4161 v h) b209 b208 b205
  have b207 : v 207 := u5x2 h.g11.c1012 b205 b206 b208 b209
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b69 : v 69 := u3x1 (d4106 v h) b379 (neg2 b172)
  exact u3x3 h.g7.c625 (neg2 b69) (neg2 b87) b25

theorem d5559 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 209 ∨ ¬ v 94 ∨ v 580 ∨ v 552 ∨ v 392 ∨ v 206 ∨ v 205 ∨ v 28 ∨ v 25 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b551 : ¬ v 551 := u2x0 h.g32.c2787 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b508 : v 508 := u10x0 (d5542 v h) b580 b552 b209 b206 b205 (neg2 b78) b26 b29 b10
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b293 : ¬ v 293 := u13x0 (d5540 v h) b580 b552 b209 b391 b206 b392 b579 b551 b205 b28 b25 b7
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b476 : ¬ v 476 := u3x0 h.g27.c2430 (neg2 b63) b29
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  exact u3x3 h.g35.c3107 (neg2 b581) (neg2 b275) b25

theorem d5560 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 94 ∨ v 330 ∨ v 282 ∨ v 240 ∨ v 136 ∨ v 28 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b378 : v 378 := u2x1 h.g27.c2410 (neg2 b475)
  have b579 : v 579 := u14x5 (d5547 v h) (neg2 b475) (neg2 b94) b330 b282 b240 b136 (neg2 b6) b7 b26 b29 b10 (neg2 b5) (neg2 b2)
  exact u3x3 h.g35.c3093 (neg2 b579) (neg2 b378) b28

theorem d5561 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 413 ∨ v 581 ∨ v 374 ∨ v 12 ∨ v 11 ∨ ¬ v 94 ∨ v 580 ∨ v 373 ∨ v 25 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b581 : ¬ v 581 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b64 : ¬ v 64 := u3x1 h.g24.c2179 (neg2 b412) b12
  have b380 : ¬ v 380 := u3x1 h.g23.c2044 (neg2 b372) b11
  exact u2x2 h.g30.c2653 b380 b64

theorem d5562 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 12 ∨ v 11 ∨ v 123 ∨ ¬ v 244 ∨ ¬ v 137 ∨ ¬ v 94 ∨ v 230 ∨ v 195 ∨ v 120 ∨ v 210 ∨ v 580 ∨ v 373 ∨ v 295 ∨ v 294 ∨ v 67 ∨ v 28 ∨ v 25 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b234 : ¬ v 234 := u2x0 h.g13.c1123 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b232 : ¬ v 232 := u2x0 h.g13.c1117 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b379 : ¬ v 379 := u13x0 (d5561 v h) b413 b581 b374 b12 b11 (neg2 b94) b580 b373 b25 b26 b29 b10
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b79 : ¬ v 79 := u2x1 h.g29.c2530 b379
  have b80 : ¬ v 80 := u2x1 h.g29.c2531 b379
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b121 : ¬ v 121 := u2x0 h.g8.c687 b58
  have b196 : ¬ v 196 := u2x0 h.g11.c977 b79
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b231 : ¬ v 231 := u2x0 h.g13.c1115 b80
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b298 : v 298 := u6x5 h.g16.c1423 (neg2 b293) b294 b295 b296 b297
  have b103 : v 103 := u2x1 h.g16.c1461 (neg2 b298)
  have b36 : v 36 := u3x2 h.g17.c1466 (neg2 b298) (neg2 b102)
  have b199 : ¬ v 199 := u2x0 h.g11.c986 (neg2 b103)
  have b45 : v 45 := u3x2 h.g13.c1193 (neg2 b244) (neg2 b103)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b197 : v 197 := u8x1 (d4735 v h) (neg2 b45) b195 (neg2 b13) b199 b196 (neg2 b5) (neg2 b9)
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  have b122 : v 122 := u6x3 h.g8.c698 b33 b120 b121 b123 b124
  have b46 : v 46 := u2x1 h.g11.c981 (neg2 b197)
  have b233 : ¬ v 233 := u2x0 h.g13.c1122 b47
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b44 : ¬ v 44 := u4x2 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b46)
  exact u6x6 h.g13.c1126 b44 b230 b231 b232 b233 b234

theorem d5563 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ v 435 ∨ v 31 ∨ v 14 ∨ ¬ v 13 ∨ v 427 ∨ v 428 ∨ v 477 ∨ v 475 ∨ v 26 ∨ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : v 582 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b329 : ¬ v 329 := u3x1 h.g35.c3116 (neg2 b582) b26
  have b437 : v 437 := u8x4 (d5374 v h) (neg2 b359) b477 b435 b475 b31 b26 b14
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b47 : v 47 := u2x1 h.g25.c2259 (neg2 b437)
  have b429 : v 429 := u5x3 h.g25.c2241 b10 b427 b428 b430
  have b45 : ¬ v 45 := u4x2 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b47)
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d5564 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 477 ∨ v 475 ∨ v 214 ∨ v 212 ∨ ¬ v 94 ∨ v 210 ∨ v 580 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b582 : ¬ v 582 := u12x0 (d5563 v h) b435 b31 b14 (neg2 b13) b427 b428 b477 b475 b26 b10 (neg2 b9)
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b281 : ¬ v 281 := u3x1 h.g35.c3108 (neg2 b581) b26
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b438 : v 438 := u5x4 h.g25.c2263 b14 b435 b436 b437
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b55 : v 55 := u2x1 h.g25.c2262 (neg2 b438)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53) (neg2 b55)

theorem d5565 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 14 ∨ v 414 ∨ v 582 ∨ v 375 ∨ v 12 ∨ v 11 ∨ ¬ v 94 ∨ v 580 ∨ v 373 ∨ v 25 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b275 : ¬ v 275 := u3x1 h.g35.c3107 (neg2 b581) b25
  have b413 : ¬ v 413 := u3x0 h.g24.c2188 (neg2 b311) b14
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b64 : ¬ v 64 := u3x1 h.g24.c2179 (neg2 b412) b12
  have b380 : ¬ v 380 := u3x1 h.g23.c2044 (neg2 b372) b11
  exact u2x2 h.g30.c2653 b380 b64

theorem d5566 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 27 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u10x0 (d5558 v h) (neg2 b27) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b76 : v 76 := u2x0 h.g14.c1283 (neg2 b62)
  have b230 : ¬ v 230 := u2x0 h.g13.c1114 (neg2 b76)
  have b195 : ¬ v 195 := u2x0 h.g11.c976 (neg2 b76)
  have b75 : v 75 := u2x0 h.g13.c1145 (neg2 b62)
  have b120 : ¬ v 120 := u2x0 h.g8.c686 (neg2 b75)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b295 : ¬ v 295 := u2x0 h.g16.c1440 (neg2 b62)
  have b294 : ¬ v 294 := u2x0 h.g16.c1428 (neg2 b62)
  have b282 : ¬ v 282 := u2x0 h.g15.c1338 (neg2 b62)
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b136 : ¬ v 136 := u9x0 (d5543 v h) b28 b25 b7 b26 b29 b10 (neg2 b9) (neg2 b2)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b70 : ¬ v 70 := u3x0 h.g7.c632 (neg2 b94) b25
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b71 : ¬ v 71 := u2x0 h.g40.c3576 (neg2 b137)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b78 : ¬ v 78 := u14x0 (d5559 v h) b209 (neg2 b94) b580 b552 b392 b206 b205 b28 b25 b7 b26 b29 b10
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b475 : ¬ v 475 := u14x0 (d5560 v h) (neg2 b94) b330 b282 b240 b136 b28 (neg2 b6) b7 b26 b29 b10 (neg2 b5) (neg2 b2)
  have b477 : ¬ v 477 := u26x0 (d5562 v h) b12 b11 b123 (neg2 b244) (neg2 b137) (neg2 b94) b230 b195 b120 b210 b580 b373 b295 b294 b67 b28 b25 b7 b26 b29 b10 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3)
  have b476 : ¬ v 476 := u16x0 (d5564 v h) b477 b475 b214 b212 (neg2 b94) b210 b580 (neg2 b27) (neg2 b6) b7 b26 b29 b10 (neg2 b9) (neg2 b5)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b582 : ¬ v 582 := u3x0 h.g35.c3118 (neg2 b341) b28
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b211 : ¬ v 211 := u8x0 (d5534 v h) b11 (neg2 b137) b375 b542 b540 b373 b67
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b379 : ¬ v 379 := u13x0 (d5565 v h) b14 b414 b582 b375 b12 b11 (neg2 b94) b580 b373 b25 b29 b10
  have b58 : ¬ v 58 := u2x1 h.g29.c2528 b379
  have b81 : ¬ v 81 := u2x1 h.g29.c2532 b379
  have b346 : v 346 := u8x1 (d5480 v h) b379 b345 b71 b58 (neg2 b341) b70 b7
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b251 : ¬ v 251 := u2x0 h.g14.c1211 b81
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b36 : v 36 := u3x2 h.g21.c1838 (neg2 b346) (neg2 b102)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  exact u6x6 h.g14.c1250 b29 b260 b261 b262 b263 b264

theorem d5567 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 508 ∨ v 242 ∨ v 580 ∨ v 552 ∨ v 240 ∨ v 206 ∨ v 205 ∨ v 26 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b209 : v 209 := u10x3 (d5542 v h) b508 b580 b552 b206 b205 (neg2 b78) b26 b29 b10
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5568 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 139 ∨ v 135 ∨ v 136 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d5569 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b136 : ¬ v 136 := u9x0 (d5543 v h) b28 b25 b7 b26 b29 b10 (neg2 b9) (neg2 b2)
  have b62 : v 62 := u10x0 (d5558 v h) (neg2 b27) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b205 : ¬ v 205 := u2x0 h.g11.c1017 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b94 : ¬ v 94 := u10x0 (d5566 v h) (neg2 b27) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u5x0 (d5568 v h) b139 b135 b136 b26
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  have b241 : ¬ v 241 := u2x1 h.g42.c3935 (neg2 b209)
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5573 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 223 ∨ v 224 ∨ v 222 ∨ ¬ v 172 ∨ v 29 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b79 : ¬ v 79 := u2x1 h.g27.c2413 (neg2 b475)
  have b80 : ¬ v 80 := u2x1 h.g27.c2414 (neg2 b475)
  have b379 : ¬ v 379 := u3x1 h.g27.c2421 (neg2 b475) b29
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b69 : v 69 := u3x1 (d4106 v h) b379 (neg2 b172)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d5574 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 223 ∨ v 224 ∨ ¬ v 86 ∨ v 222 ∨ ¬ v 137 ∨ v 68 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b80 : ¬ v 80 := u2x1 h.g24.c2153 b376
  have b67 : ¬ v 67 := u2x0 h.g7.c601 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d5575 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ ¬ v 94 ∨ v 62 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b27 : ¬ v 27 := u9x0 (d5569 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b78 : ¬ v 78 := u8x0 (d5546 v h) b62 b1 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b136 : ¬ v 136 := u7x1 (d5440 v h) b62 b26 b27 b7 (neg2 b5) (neg2 b2)
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b135 : ¬ v 135 := u7x1 (d5446 v h) b341 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b58 : ¬ v 58 := u7x0 (d5449 v h) b341 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b205 : ¬ v 205 := u3x0 h.g11.c1022 (neg2 b57) b7
  have b294 : ¬ v 294 := u3x0 h.g16.c1433 (neg2 b57) b7
  have b207 : ¬ v 207 := u5x0 (d5568 v h) b139 b135 b136 b26
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b242 : ¬ v 242 := u3x0 h.g13.c1176 (neg2 b85) b10
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b209 : ¬ v 209 := u5x0 (d4948 v h) b242 b241 b240 b29
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b208 : v 208 := u5x3 h.g11.c1012 b205 b206 b207 b209
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b213 : v 213 := u10x6 (d5450 v h) b341 b212 b214 b62 b26 b27 b7 (neg2 b5) (neg2 b2)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b376 : v 376 := u9x0 (d5574 v h) b223 b224 (neg2 b86) b222 (neg2 b137) b68 (neg2 b8) (neg2 b3)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b297 : v 297 := u12x4 (d5470 v h) b483 (neg2 b137) b294 (neg2 b244) b341 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b485 : v 485 := u5x3 h.g28.c2471 b26 b483 b484 b486
  have b491 : v 491 := u9x3 (d5394 v h) b62 b494 b486 b483 b26 b29 (neg2 b9) (neg2 b2)
  have b96 : v 96 := u2x1 h.g16.c1454 (neg2 b297)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b80 : ¬ v 80 := u2x1 h.g29.c2531 b379
  have b20 : ¬ v 20 := u4x1 h.g4.c373 (neg2 b18) (neg2 b42) (neg2 b44)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b220 : v 220 := u6x1 h.g12.c1098 b20 b221 b222 b223 b224
  exact u2x2 h.g12.c1086 (neg2 b220) (neg2 b73)

theorem d5576 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 224 ∨ v 214 ∨ ¬ v 18 ∨ v 222 ∨ v 212 ∨ ¬ v 172 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b376 : ¬ v 376 := u3x1 h.g27.c2419 (neg2 b475) b26
  have b223 : v 223 := u8x1 (d5573 v h) (neg2 b475) b224 b222 (neg2 b172) b29 (neg2 b8) (neg2 b3)
  have b213 : v 213 := u5x3 (d5452 v h) b376 b212 b214 b7
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d5577 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 224 ∨ v 214 ∨ ¬ v 86 ∨ ¬ v 137 ∨ v 489 ∨ v 485 ∨ v 62 ∨ v 27 ∨ v 7 ∨ v 26 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b489 : ¬ v 489 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b490 : ¬ v 490 := u2x0 h.g28.c2481 b51
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b487 : v 487 := u5x1 h.g28.c2482 b27 b488 b489 b490
  have b483 : v 483 := u5x1 h.g28.c2471 b26 b484 b485 b486
  have b377 : ¬ v 377 := u2x1 h.g28.c2473 (neg2 b487)
  have b376 : ¬ v 376 := u2x1 h.g28.c2462 (neg2 b483)
  have b58 : ¬ v 58 := u2x1 h.g26.c2276 b377
  have b213 : v 213 := u5x3 (d5452 v h) b376 b212 b214 b7
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b223 : v 223 := u9x1 (d5574 v h) b376 b224 (neg2 b86) b222 (neg2 b137) b68 (neg2 b8) (neg2 b3)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d5578 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 62 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b78 : ¬ v 78 := u8x0 (d5546 v h) b62 b1 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b27 : ¬ v 27 := u9x0 (d5569 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b136 : ¬ v 136 := u7x1 (d5440 v h) b62 b26 b27 b7 (neg2 b5) (neg2 b2)
  have b492 : ¬ v 492 := u2x0 h.g28.c2485 b62
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b341 : v 341 := u11x0 (d5575 v h) (neg2 b94) b62 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b293 : ¬ v 293 := u11x0 (d5556 v h) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7
  have b135 : ¬ v 135 := u8x0 (d5485 v h) b375 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b493 : ¬ v 493 := u2x0 h.g28.c2487 b293
  have b80 : ¬ v 80 := u7x1 (d5428 v h) b293 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 (d4956 v h) b135
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b53 : ¬ v 53 := u16x0 (d5577 v h) b224 b214 (neg2 b86) (neg2 b137) b489 b485 b62 b27 b7 b26 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b494 : ¬ v 494 := u2x0 h.g28.c2492 b53
  have b491 : v 491 := u5x1 h.g28.c2493 b29 b492 b493 b494
  have b379 : ¬ v 379 := u2x1 h.g28.c2484 (neg2 b491)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u3x1 (d4106 v h) b379 (neg2 b172)
  have b57 : v 57 := u2x0 h.g7.c594 (neg2 b63)
  have b73 : v 73 := u2x0 h.g10.c870 (neg2 b63)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d5579 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 205 ∨ v 207 ∨ v 208 ∨ v 240 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u2x1 h.g41.c3766 (neg2 b138)
  have b241 : ¬ v 241 := u2x1 h.g41.c3806 (neg2 b138)
  have b242 : ¬ v 242 := u2x1 h.g41.c3807 (neg2 b138)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5580 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 139 ∨ v 208 ∨ v 240 ∨ v 62 ∨ v 27 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b136 : ¬ v 136 := u7x1 (d5440 v h) b62 b26 b27 b7 (neg2 b5) (neg2 b2)
  have b135 : ¬ v 135 := u7x1 (d5446 v h) b341 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b58 : ¬ v 58 := u7x0 (d5449 v h) b341 b62 b26 b27 (neg2 b5) (neg2 b2)
  have b207 : ¬ v 207 := u5x0 (d5568 v h) b139 b135 b136 b26
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b205 : ¬ v 205 := u3x0 h.g11.c1022 (neg2 b57) b7
  have b138 : ¬ v 138 := u6x0 (d5579 v h) b205 b207 b208 b240 b29
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b242 : ¬ v 242 := u3x0 h.g13.c1176 (neg2 b85) b10
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5581 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 207 ∨ v 208 ∨ v 240 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u2x1 h.g41.c3765 (neg2 b138)
  exact u6x6 (d5579 v h) (neg2 b138) b205 b207 b208 b240 b29

theorem d5582 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ v 208 ∨ v 62 ∨ v 27 ∨ v 1 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : ¬ v 170 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u8x0 (d5546 v h) b62 b1 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b595 : ¬ v 595 := u3x0 h.g37.c3267 (neg2 b378) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b567 : ¬ v 567 := u3x0 h.g34.c2970 (neg2 b378) b7
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b136 : ¬ v 136 := u7x1 (d5440 v h) b62 b26 b27 b7 (neg2 b5) (neg2 b2)
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b341 : v 341 := u12x0 (d5580 v h) b139 b208 b240 b62 b27 b7 b26 b29 b10 (neg2 b5) (neg2 b2)
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b542 : ¬ v 542 := u3x0 h.g31.c2698 (neg2 b341) b7
  have b598 : ¬ v 598 := u3x0 h.g37.c3292 (neg2 b341) b7
  have b570 : ¬ v 570 := u3x0 h.g34.c2995 (neg2 b341) b7
  have b375 : ¬ v 375 := u3x0 h.g23.c2067 (neg2 b341) b7
  have b293 : ¬ v 293 := u11x0 (d5556 v h) b570 b598 b542 b394 b595 b539 b567 b391 b1 b7
  have b135 : ¬ v 135 := u8x0 (d5485 v h) b375 b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b80 : ¬ v 80 := u7x1 (d5428 v h) b293 b62 b26 b29 (neg2 b9) (neg2 b2)
  have b207 : ¬ v 207 := u5x0 (d5568 v h) b139 b135 b136 b26
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b138 : ¬ v 138 := u5x0 (d5581 v h) b207 b208 b240 b29
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b205 : ¬ v 205 := u2x1 h.g41.c3757 (neg2 b137)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u5x5 (d4948 v h) (neg2 b209) b242 b241 b240 b29

theorem d5583 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u9x0 (d5569 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : ¬ v 78 := u8x0 (d5546 v h) b62 b1 b7 b26 b29 (neg2 b9) (neg2 b2)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b240 : ¬ v 240 := u3x0 h.g13.c1161 (neg2 b72) b10
  have b94 : ¬ v 94 := u10x0 (d5578 v h) b62 b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b170 : v 170 := u12x0 (d5582 v h) b208 b62 b27 b1 b7 b26 b29 b10 (neg2 b9) (neg2 b5) (neg2 b2)
  have b139 : ¬ v 139 := u2x0 h.g41.c3734 (neg2 b170)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b341 : v 341 := u12x0 (d5580 v h) b139 b208 b240 b62 b27 b7 b26 b29 b10 (neg2 b5) (neg2 b2)
  have b375 : v 375 := u8x1 (d5485 v h) (neg2 b135) b62 b7 b26 b29 (neg2 b9) (neg2 b2)
  exact u3x3 h.g23.c2067 (neg2 b375) (neg2 b341) b7

theorem d5584 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 13 ∨ v 253 ∨ ¬ v 28 ∨ v 224 ∨ ¬ v 136 ∨ ¬ v 94 ∨ v 260 ∨ v 220 ∨ v 250 ∨ v 170 ∨ v 67 ∨ v 27 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b260 : ¬ v 260 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b18 : v 18 := u4x3 (d4983 v h) (neg2 b171) b27 b26
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b81 : ¬ v 81 := u6x3 (d5099 v h) (neg2 b136) b26 b25 (neg2 b18) (neg2 b17)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b222 : v 222 := u6x3 h.g12.c1098 b20 b220 b221 b223 b224
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b16 : ¬ v 16 := u4x1 h.g2.c218 (neg2 b8) (neg2 b28) (neg2 b32)
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d5585 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 186 ∨ ¬ v 374 ∨ ¬ v 86 ∨ ¬ v 13 ∨ ¬ v 28 ∨ v 508 ∨ v 460 ∨ ¬ v 31 ∨ ¬ v 244 ∨ ¬ v 58 ∨ v 547 ∨ v 507 ∨ v 188 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 9 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b21 : ¬ v 21 := u4x2 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b23)
  have b19 : ¬ v 19 := u4x2 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b23)
  have b20 : ¬ v 20 := u4x0 h.g3.c329 (neg2 b23) (neg2 b28) (neg2 b31)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b299 : ¬ v 299 := u7x0 (d4151 v h) b548 b19 b21 b460 (neg2 b58) (neg2 b86)
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b347 : v 347 := u2x1 h.g29.c2568 (neg2 b510)
  have b305 : ¬ v 305 := u3x1 h.g23.c2061 (neg2 b374) b11
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b549 : ¬ v 549 := u2x0 h.g32.c2768 b305
  exact u5x5 h.g31.c2743 (neg2 b86) b547 b548 b549 b550

theorem d5586 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 275 ∨ ¬ v 86 ∨ v 222 ∨ ¬ v 65 ∨ v 448 ∨ v 224 ∨ v 447 ∨ v 221 ∨ v 547 ∨ v 220 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b447 : ¬ v 447 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b549 : ¬ v 549 := u3x0 h.g32.c2769 (neg2 b275) b17
  have b450 : v 450 := u5x4 h.g26.c2334 b17 b447 b448 b449
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  have b335 : v 335 := u2x1 h.g26.c2331 (neg2 b450)
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d5587 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 86 ∨ v 222 ∨ ¬ v 13 ∨ ¬ v 28 ∨ ¬ v 65 ∨ v 508 ∨ v 460 ∨ v 448 ∨ ¬ v 31 ∨ v 224 ∨ ¬ v 244 ∨ v 221 ∨ ¬ v 136 ∨ v 188 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b371 : v 371 := u2x0 h.g22.c2025 (neg2 b78)
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2746 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b23 : v 23 := u14x0 (d5586 v h) (neg2 b275) (neg2 b86) b222 (neg2 b65) b448 b224 b447 b221 b547 b220 (neg2 b6) (neg2 b8) (neg2 b3)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b186 : v 186 := u18x1 (d5585 v h) (neg2 b23) (neg2 b374) (neg2 b86) (neg2 b13) (neg2 b28) b508 b460 (neg2 b31) (neg2 b244) (neg2 b58) b547 b507 b188 (neg2 b62) b27 (neg2 b9) (neg2 b5)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  exact u2x2 h.g11.c949 (neg2 b186) b79

theorem d5588 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 222 ∨ ¬ v 13 ∨ v 327 ∨ ¬ v 28 ∨ ¬ v 65 ∨ v 508 ∨ v 460 ∨ v 448 ∨ ¬ v 31 ∨ v 224 ∨ ¬ v 244 ∨ v 221 ∨ ¬ v 136 ∨ v 188 ∨ v 373 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c217 (neg2 b8) (neg2 b28) (neg2 b31)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b68 : v 68 := u3x2 (d5167 v h) (neg2 b136) b67
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b619 : ¬ v 619 := u2x0 h.g39.c3505 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b372 : ¬ v 372 := u2x0 h.g23.c2034 (neg2 b78)
  have b324 : ¬ v 324 := u2x0 h.g19.c1665 (neg2 b62)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b374 : ¬ v 374 := u23x0 (d5587 v h) (neg2 b86) b222 (neg2 b13) (neg2 b28) (neg2 b65) b508 b460 b448 (neg2 b31) b224 (neg2 b244) b221 (neg2 b136) b188 (neg2 b62) b27 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : ¬ v 413 := u4x3 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375)
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b55 : ¬ v 55 := u4x3 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53)
  have b90 : ¬ v 90 := u3x1 h.g10.c904 (neg2 b172) b51
  have b438 : ¬ v 438 := u2x0 h.g25.c2262 b55
  have b620 : ¬ v 620 := u3x0 h.g40.c3526 (neg2 b65) b55
  have b326 : ¬ v 326 := u2x0 h.g19.c1684 b90
  have b437 : v 437 := u5x3 h.g25.c2263 b14 b435 b436 b438
  have b328 : v 328 := u6x5 h.g18.c1660 (neg2 b323) b324 b325 b326 b327
  have b281 : v 281 := u2x1 h.g25.c2257 (neg2 b437)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b621 : ¬ v 621 := u3x0 h.g40.c3529 (neg2 b281) b50
  exact u4x4 (d4247 v h) (neg2 b104) b621 b619 b620

theorem d5589 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 476 ∨ ¬ v 136 ∨ ¬ v 94 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b31 : v 31 := u7x2 (d5493 v h) (neg2 b476) (neg2 b78) (neg2 b94) b26 b29 b10
  have b62 : v 62 := u9x0 (d5583 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b581 : ¬ v 581 := u6x0 (d5492 v h) b508 (neg2 b78) b26 b29 b10
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b582 : ¬ v 582 := u6x0 (d5541 v h) b508 (neg2 b78) b26 b29 b10
  have b580 : v 580 := u5x2 h.g35.c3081 (neg2 b94) b579 b581 b582
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b14 : ¬ v 14 := u4x1 h.g2.c217 (neg2 b8) (neg2 b28) (neg2 b31)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b27 : ¬ v 27 := u9x0 (d5569 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b460 : ¬ v 460 := u2x0 h.g27.c2359 b61
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b80 : ¬ v 80 := u3x1 h.g8.c756 (neg2 b136) b26
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b87 : ¬ v 87 := u19x0 (d5584 v h) (neg2 b13) b253 (neg2 b28) b224 (neg2 b136) (neg2 b94) b260 b220 b250 b170 b67 b27 b26 b29 b10 (neg2 b8) (neg2 b3) (neg2 b2)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b172 : ¬ v 172 := u24x0 (d5588 v h) b222 (neg2 b13) b327 (neg2 b28) (neg2 b65) b508 b460 b448 (neg2 b31) b224 (neg2 b244) b221 (neg2 b136) b188 b373 (neg2 b62) b27 (neg2 b6) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b18 : v 18 := u4x3 (d4983 v h) (neg2 b171) b27 b26
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  exact u6x6 h.g12.c1098 b20 b220 b221 b222 b223 b224

theorem d5590 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 136 ∨ ¬ v 94 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u9x0 (d5583 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b251 : ¬ v 251 := u2x0 h.g14.c1212 (neg2 b78)
  have b27 : ¬ v 27 := u9x0 (d5569 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b260 : ¬ v 260 := u2x0 h.g14.c1238 (neg2 b74)
  have b72 : v 72 := u2x0 h.g8.c731 (neg2 b62)
  have b250 : ¬ v 250 := u2x0 h.g14.c1210 (neg2 b72)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b31 : v 31 := u7x2 (d5493 v h) (neg2 b476) (neg2 b78) (neg2 b94) b26 b29 b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b581 : ¬ v 581 := u6x0 (d5492 v h) b508 (neg2 b78) b26 b29 b10
  have b582 : ¬ v 582 := u6x0 (d5541 v h) b508 (neg2 b78) b26 b29 b10
  have b580 : v 580 := u5x2 h.g35.c3081 (neg2 b94) b579 b581 b582
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b14 : ¬ v 14 := u4x1 h.g2.c217 (neg2 b8) (neg2 b28) (neg2 b31)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b13 : ¬ v 13 := u12x0 (d5589 v h) (neg2 b476) (neg2 b136) (neg2 b94) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : v 212 := u6x2 (d5419 v h) (neg2 b62) b214 (neg2 b136) b213 b7
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b171 : v 171 := u4x3 (d4831 v h) b172 b173 b170
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b18 : v 18 := u4x3 (d4983 v h) (neg2 b171) b27 b26
  have b17 : v 17 := u3x2 (d4719 v h) (neg2 b171) b67
  have b254 : v 254 := u6x5 h.g14.c1222 b10 b250 b251 b252 b253
  have b81 : ¬ v 81 := u6x3 (d5099 v h) (neg2 b136) b26 b25 (neg2 b18) (neg2 b17)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b261 : ¬ v 261 := u2x0 h.g14.c1239 b81
  have b32 : ¬ v 32 := u4x3 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b28)
  have b264 : v 264 := u6x5 h.g14.c1250 b29 b260 b261 b262 b263
  exact u2x2 h.g14.c1249 (neg2 b264) b32

theorem d5591 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 476 ∨ ¬ v 102 ∨ v 435 ∨ v 427 ∨ v 523 ∨ v 391 ∨ v 436 ∨ v 428 ∨ v 611 ∨ v 579 ∨ v 507 ∨ v 475 ∨ v 412 ∨ v 411 ∨ ¬ v 94 ∨ v 524 ∨ v 392 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b523 : ¬ v 523 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b524 : ¬ v 524 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b430 : v 430 := u5x4 h.g25.c2241 b10 b427 b428 b429
  have b323 : v 323 := u2x1 h.g23.c2101 (neg2 b394)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b37 : ¬ v 37 := u4x1 h.g6.c551 (neg2 b36) (neg2 b52) (neg2 b53)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b14 : ¬ v 14 := u9x3 (d5423 v h) (neg2 b329) b580 b476 (neg2 b94) b579 b475 b26 (neg2 b8)
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b438 : v 438 := u5x4 h.g25.c2263 b14 b435 b436 b437
  have b39 : v 39 := u3x2 h.g39.c3451 (neg2 b613) (neg2 b311)
  have b55 : v 55 := u2x1 h.g25.c2262 (neg2 b438)
  exact u4x4 h.g6.c553 (neg2 b36) (neg2 b39) (neg2 b52) (neg2 b55)

theorem d5592 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ ¬ v 102 ∨ ¬ v 3 ∨ v 435 ∨ v 427 ∨ v 523 ∨ v 391 ∨ v 436 ∨ v 428 ∨ v 611 ∨ v 579 ∨ v 507 ∨ v 475 ∨ v 412 ∨ v 411 ∨ ¬ v 94 ∨ v 524 ∨ v 392 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b435 : ¬ v 435 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b427 : ¬ v 427 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b523 : ¬ v 523 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b611 : ¬ v 611 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b524 : ¬ v 524 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b477 : ¬ v 477 := u24x0 (d5591 v h) b476 (neg2 b102) b435 b427 b523 b391 b436 b428 b611 b579 b507 b475 b412 b411 (neg2 b94) b524 b392 b7 b26 b29 b10 (neg2 b8) (neg2 b3)
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b394 : ¬ v 394 := u2x0 h.g23.c2102 (neg2 b341)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b393 : v 393 := u5x3 h.g23.c2104 b7 b391 b392 b394
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b429 : v 429 := u5x3 h.g25.c2241 b10 b427 b428 b430
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b37 : ¬ v 37 := u4x1 h.g6.c523 (neg2 b36) (neg2 b44) (neg2 b45)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b613 : ¬ v 613 := u3x0 h.g39.c3445 (neg2 b275) b33
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b28 : v 28 := u3x2 h.g35.c3118 (neg2 b582) (neg2 b341)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  have b31 : v 31 := u3x2 h.g28.c2448 (neg2 b478) (neg2 b359)
  exact u4x4 h.g5.c441 (neg2 b28) (neg2 b31) (neg2 b36) (neg2 b39)

theorem d5593 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 94 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b62 : v 62 := u9x0 (d5583 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b524 : ¬ v 524 := u2x0 h.g30.c2612 (neg2 b62)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b475 : ¬ v 475 := u2x0 h.g27.c2412 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b507 : ¬ v 507 := u2x0 h.g29.c2538 (neg2 b78)
  have b381 : v 381 := u2x0 h.g33.c2952 (neg2 b78)
  have b579 : ¬ v 579 := u2x0 h.g35.c3084 (neg2 b78)
  have b611 : ¬ v 611 := u2x0 h.g38.c3422 (neg2 b78)
  have b241 : ¬ v 241 := u3x0 h.g13.c1169 (neg2 b78) b10
  have b428 : ¬ v 428 := u2x0 h.g25.c2233 b60
  have b436 : ¬ v 436 := u2x0 h.g25.c2255 b60
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b435 : ¬ v 435 := u2x0 h.g25.c2254 (neg2 b381)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b476 : ¬ v 476 := u11x0 (d5590 v h) (neg2 b136) (neg2 b94) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u23x23 (d5592 v h) b476 (neg2 b102) (neg2 b3) b435 b427 b523 b391 b436 b428 b611 b579 b507 b475 b412 b411 (neg2 b94) b524 b392 b7 b26 b29 b10 (neg2 b8)

theorem d5594 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 445 ∨ v 413 ∨ ¬ v 293 ∨ v 19 ∨ ¬ v 102 ∨ ¬ v 172 ∨ ¬ v 137 ∨ v 333 ∨ ¬ v 62 ∨ v 4 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b332 : ¬ v 332 := u3x0 h.g19.c1731 (neg2 b85) b4
  have b524 : ¬ v 524 := u2x0 h.g30.c2612 (neg2 b62)
  have b330 : ¬ v 330 := u2x0 h.g19.c1710 (neg2 b62)
  have b411 : ¬ v 411 := u2x0 h.g24.c2160 (neg2 b78)
  have b412 : ¬ v 412 := u2x0 h.g24.c2174 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 h.g26.c2286 (neg2 b78)
  have b378 : v 378 := u2x0 h.g27.c2403 (neg2 b78)
  have b547 : ¬ v 547 := u2x0 h.g31.c2746 (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b444 : ¬ v 444 := u4x3 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b414)
  have b334 : v 334 := u6x5 h.g19.c1705 (neg2 b329) b330 b331 b332 b333
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b34 : v 34 := u3x2 h.g19.c1748 (neg2 b334) (neg2 b102)
  have b36 : v 36 := u5x0 h.g30.c2619 b523 b524 b525 b526
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  have b20 : ¬ v 20 := u4x1 h.g4.c345 (neg2 b18) (neg2 b34) (neg2 b36)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b549 : ¬ v 549 := u3x0 h.g32.c2772 (neg2 b293) b20
  exact u5x5 h.g31.c2743 (neg2 b86) b547 b548 b549 b550

theorem d5595 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 28 ∨ ¬ v 477 ∨ v 21 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ v 27 ∨ v 29 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b581 : ¬ v 581 := u3x0 h.g35.c3110 (neg2 b293) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b507 : v 507 := u4x0 h.g29.c2535 b508 b509 b510
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  exact u3x3 h.g7.c624 (neg2 b69) (neg2 b86) b17

theorem d5596 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 224 ∨ v 214 ∨ ¬ v 18 ∨ v 222 ∨ v 212 ∨ ¬ v 172 ∨ v 220 ∨ v 210 ∨ v 7 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b220 : ¬ v 220 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b80 : ¬ v 80 := u2x1 h.g24.c2162 (neg2 b411)
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b69 : v 69 := u3x1 (d4106 v h) b379 (neg2 b172)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : v 223 := u6x4 h.g12.c1098 b20 b220 b221 b222 b224
  exact u2x2 h.g12.c1094 (neg2 b223) b23

theorem d5597 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ v 14 ∨ v 63 ∨ v 413 ∨ v 521 ∨ v 517 ∨ v 411 ∨ v 27 ∨ v 26 ∨ v 10 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b60 : ¬ v 60 := u3x1 h.g35.c3100 (neg2 b580) b26
  have b61 : ¬ v 61 := u3x1 h.g35.c3101 (neg2 b580) b27
  have b412 : ¬ v 412 := u3x0 h.g24.c2180 (neg2 b65) b14
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b34 : v 34 := u5x0 h.g30.c2597 b515 b516 b517 b518
  have b35 : v 35 := u5x0 h.g30.c2608 b519 b520 b521 b522
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d5598 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 549 ∨ v 547 ∨ v 443 ∨ v 445 ∨ v 19 ∨ ¬ v 86 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b549 : ¬ v 549 := fun z => rejected (Or.inr (Or.inl z))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b550 : v 550 := u5x4 h.g31.c2743 (neg2 b86) b547 b548 b549
  have b335 : v 335 := u2x1 h.g26.c2316 (neg2 b446)
  exact u3x3 h.g32.c2779 (neg2 b550) (neg2 b335) b19

theorem d5599 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 23 ∨ ¬ v 13 ∨ v 547 ∨ v 443 ∨ ¬ v 28 ∨ ¬ v 30 ∨ v 445 ∨ ¬ v 477 ∨ v 19 ∨ ¬ v 172 ∨ ¬ v 137 ∨ ¬ v 62 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b275 : ¬ v 275 := u3x1 h.g28.c2435 (neg2 b477) b25
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b393 : ¬ v 393 := u2x0 h.g23.c2099 (neg2 b293)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b31 : v 31 := u3x2 h.g28.c2440 (neg2 b477) (neg2 b311)
  have b549 : ¬ v 549 := u3x0 h.g32.c2774 (neg2 b311) b23
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b20 : v 20 := u8x0 (d5598 v h) b549 b547 b443 b445 b19 (neg2 b86) (neg2 b62)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 (d4710 v h) (neg2 b172) b17
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b68 : v 68 := u4x2 (d4331 v h) (neg2 b137) b69 b67
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b54 : ¬ v 54 := u4x3 h.g5.c496 (neg2 b28) (neg2 b30) (neg2 b52)
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  exact u2x2 h.g24.c2125 (neg2 b402) b54

theorem d5600 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 547 ∨ v 443 ∨ v 579 ∨ ¬ v 28 ∨ v 63 ∨ ¬ v 30 ∨ v 521 ∨ v 517 ∨ ¬ v 477 ∨ v 411 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b580 : ¬ v 580 := u12x0 (d5597 v h) b14 b63 b413 b521 b517 b411 b27 b26 b10 (neg2 b5) (neg2 b2)
  have b311 : ¬ v 311 := u16x0 (d5599 v h) b23 (neg2 b13) b547 b443 (neg2 b28) (neg2 b30) b445 (neg2 b477) b19 (neg2 b172) (neg2 b137) (neg2 b62) b7 (neg2 b8) (neg2 b3)
  have b581 : ¬ v 581 := u2x0 h.g35.c3106 b311
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b446 : ¬ v 446 := u3x0 h.g26.c2322 (neg2 b359) b23
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b444 : v 444 := u4x1 h.g26.c2283 b443 b445 b446
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b378 : ¬ v 378 := u3x1 h.g23.c2042 (neg2 b372) b7
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b69 : v 69 := u3x1 (d4088 v h) b378 (neg2 b172)
  exact u3x3 h.g7.c624 (neg2 b69) (neg2 b86) b17

theorem d5601 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 477 ∨ v 21 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b78 : ¬ v 78 := u12x0 (d5594 v h) b445 b413 (neg2 b293) b19 (neg2 b102) (neg2 b172) (neg2 b137) b333 (neg2 b62) b4 b10
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b374 : ¬ v 374 := u3x0 h.g23.c2059 (neg2 b293) b7
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b411 : ¬ v 411 := u14x0 (d5596 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b220 b210 b7 b10 (neg2 b8) (neg2 b3) (neg2 b2)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b28 : v 28 := u11x1 (d5595 v h) b63 (neg2 b477) b21 (neg2 b137) (neg2 b94) (neg2 b62) b27 b29 (neg2 b8) (neg2 b3)
  have b579 : ¬ v 579 := u3x0 h.g35.c3094 (neg2 b379) b29
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b25 : ¬ v 25 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b28)
  have b13 : ¬ v 13 := u23x0 (d5600 v h) b547 b443 b579 (neg2 b28) b63 (neg2 b30) b521 b517 (neg2 b477) b411 (neg2 b137) (neg2 b94) (neg2 b62) b27 (neg2 b6) b7 b26 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b211 : v 211 := u6x2 h.g12.c1070 b7 b210 b212 b213 b214
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b372 : ¬ v 372 := u2x0 h.g23.c2036 (neg2 b80)
  have b539 : ¬ v 539 := u2x0 h.g30.c2666 (neg2 b80)
  have b68 : ¬ v 68 := u3x0 h.g7.c618 (neg2 b80) b25
  have b375 : v 375 := u4x3 h.g23.c2031 b372 b373 b374
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  exact u5x5 h.g30.c2661 (neg2 b84) b539 b540 b541 b542

theorem d5602 (v : Nat → Prop) (h : Inputs v) : ¬ v 579 ∨ v 223 ∨ v 224 ∨ ¬ v 86 ∨ ¬ v 137 ∨ v 26 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b579 : v 579 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b58 : ¬ v 58 := u2x1 h.g35.c3083 (neg2 b579)
  have b376 : ¬ v 376 := u3x1 h.g35.c3091 (neg2 b579) b26
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u9x9 (d5574 v h) b376 b223 b224 (neg2 b86) b222 (neg2 b137) b68 (neg2 b8) (neg2 b3)

theorem d5603 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 546 ∨ v 582 ∨ v 443 ∨ v 544 ∨ v 580 ∨ ¬ v 30 ∨ v 445 ∨ ¬ v 477 ∨ v 224 ∨ ¬ v 172 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b579 : ¬ v 579 := u8x0 (d5602 v h) b223 b224 (neg2 b86) (neg2 b137) b26 (neg2 b8) (neg2 b3)
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b28 : v 28 := u3x2 h.g35.c3110 (neg2 b581) (neg2 b293)
  have b545 : ¬ v 545 := u3x0 h.g31.c2733 (neg2 b311) b14
  have b547 : v 547 := u16x3 (d5599 v h) (neg2 b311) b23 (neg2 b13) b443 (neg2 b28) (neg2 b30) b445 (neg2 b477) b19 (neg2 b172) (neg2 b137) (neg2 b62) b7 (neg2 b8) (neg2 b3)
  have b543 : v 543 := u5x1 h.g31.c2702 (neg2 b85) b544 b545 b546
  have b58 : ¬ v 58 := u2x1 h.g31.c2745 (neg2 b547)
  have b376 : ¬ v 376 := u3x1 h.g31.c2712 (neg2 b543) b4
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  exact u9x9 (d5574 v h) b376 b223 b224 (neg2 b86) b222 (neg2 b137) b68 (neg2 b8) (neg2 b3)

theorem d5604 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 476 ∨ v 21 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b411 : ¬ v 411 := u14x0 (d5596 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b220 b210 b7 b10 (neg2 b8) (neg2 b3) (neg2 b2)
  have b475 : ¬ v 475 := u13x0 (d5576 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b7 b26 b29 (neg2 b8) (neg2 b3) (neg2 b2)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b99 : ¬ v 99 := u3x1 h.g13.c1190 (neg2 b244) b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b150 : ¬ v 150 := u2x0 h.g9.c810 (neg2 b74)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b281 : ¬ v 281 := u3x1 h.g28.c2436 (neg2 b477) b26
  have b287 : ¬ v 287 := u3x1 h.g28.c2437 (neg2 b477) b27
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b78 : ¬ v 78 := u12x0 (d5594 v h) b445 b413 (neg2 b293) b19 (neg2 b102) (neg2 b172) (neg2 b137) b333 (neg2 b62) b4 b10
  have b151 : ¬ v 151 := u2x0 h.g9.c811 b78
  have b152 : v 152 := u6x3 h.g9.c822 b26 b150 b151 b153 b154
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b63 : v 63 := u16x0 (d5601 v h) (neg2 b477) b21 (neg2 b137) (neg2 b94) (neg2 b62) b27 (neg2 b6) b7 b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b443 : ¬ v 443 := u4x3 h.g41.c3721 (neg2 b137) (neg2 b172) (neg2 b414)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b13 : ¬ v 13 := u21x0 (d5603 v h) b546 b582 b443 b544 b580 (neg2 b30) b445 (neg2 b477) b224 (neg2 b172) (neg2 b137) (neg2 b94) (neg2 b62) (neg2 b6) b7 b26 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b376 : v 376 := u5x0 (d5452 v h) b212 b214 b213 b7
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b14 : ¬ v 14 := u9x3 (d5423 v h) (neg2 b329) b580 b476 (neg2 b94) b579 b475 b26 (neg2 b8)
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  exact u3x3 h.g31.c2733 (neg2 b545) (neg2 b311) b14

theorem d5606 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 223 ∨ v 224 ∨ ¬ v 86 ∨ v 222 ∨ ¬ v 137 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d5607 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 63 ∨ ¬ v 478 ∨ ¬ v 86 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ ¬ v 6 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b427 : ¬ v 427 := u2x0 h.g25.c2232 (neg2 b379)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b507 : ¬ v 507 := u9x0 (d5606 v h) b223 b224 (neg2 b86) b222 (neg2 b137) (neg2 b62) (neg2 b8) (neg2 b3)
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b582 : v 582 := u8x2 (d5530 v h) b63 b507 (neg2 b478) (neg2 b94) b26 b29 b10
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b545 : ¬ v 545 := u3x0 h.g31.c2732 (neg2 b299) b10
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b428 : v 428 := u5x2 h.g25.c2241 b10 b427 b429 b430
  have b544 : v 544 := u5x2 h.g31.c2702 (neg2 b85) b543 b545 b546
  have b60 : v 60 := u2x1 h.g25.c2233 (neg2 b428)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d5608 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 341 ∨ ¬ v 137 ∨ v 540 ∨ v 392 ∨ v 67 ∨ v 1 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b211 : v 211 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u2x1 h.g12.c1059 (neg2 b211)
  have b58 : ¬ v 58 := u2x1 h.g12.c1060 (neg2 b211)
  have b371 : v 371 := u2x0 h.g22.c2027 (neg2 b80)
  have b378 : v 378 := u2x0 h.g27.c2405 (neg2 b80)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b69 : v 69 := u4x1 (d4331 v h) (neg2 b137) b68 b67
  have b84 : ¬ v 84 := u8x1 (d5435 v h) (neg2 b341) b391 (neg2 b371) b540 b392 b1 b7
  exact u2x2 h.g7.c622 (neg2 b69) b84

theorem d5609 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 21 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b411 : ¬ v 411 := u14x0 (d5596 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b220 b210 b7 b10 (neg2 b8) (neg2 b3) (neg2 b2)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b329 : ¬ v 329 := u3x1 h.g28.c2444 (neg2 b478) b26
  have b335 : ¬ v 335 := u3x1 h.g28.c2445 (neg2 b478) b27
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b211 : ¬ v 211 := u8x0 (d5608 v h) (neg2 b341) (neg2 b137) b540 b392 b67 b1 b7
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b63 : v 63 := u15x1 (d5607 v h) (neg2 b13) (neg2 b478) (neg2 b86) (neg2 b137) (neg2 b94) (neg2 b62) (neg2 b6) b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b580 : ¬ v 580 := u3x0 h.g35.c3103 (neg2 b63) b29
  have b412 : ¬ v 412 := u3x0 h.g24.c2178 (neg2 b63) b10
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b579 : ¬ v 579 := u8x0 (d5602 v h) b223 b224 (neg2 b86) (neg2 b137) b26 (neg2 b8) (neg2 b3)
  have b507 : ¬ v 507 := u9x0 (d5606 v h) b223 b224 (neg2 b86) b222 (neg2 b137) (neg2 b62) (neg2 b8) (neg2 b3)
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b443 : ¬ v 443 := u4x3 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b413)
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  have b581 : ¬ v 581 := u3x0 h.g35.c3108 (neg2 b281) b26
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b508 : v 508 := u4x1 h.g29.c2535 b507 b509 b510
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b549 : ¬ v 549 := u3x0 h.g32.c2771 (neg2 b287) b19
  have b36 : v 36 := u3x2 h.g29.c2556 (neg2 b508) (neg2 b62)
  have b550 : ¬ v 550 := u3x0 h.g32.c2782 (neg2 b359) b23
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b547 : v 547 := u5x1 h.g31.c2743 (neg2 b86) b548 b549 b550
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  exact u2x2 h.g26.c2275 b377 b61

theorem d5610 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ ¬ v 30 ∨ v 399 ∨ v 391 ∨ v 447 ∨ v 400 ∨ v 448 ∨ ¬ v 476 ∨ v 547 ∨ v 23 ∨ ¬ v 13 ∨ v 224 ∨ ¬ v 86 ∨ v 222 ∨ ¬ v 62 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b399 : ¬ v 399 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b391 : ¬ v 391 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b447 : ¬ v 447 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b400 : ¬ v 400 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b448 : ¬ v 448 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b392 : ¬ v 392 := u2x0 h.g23.c2097 (neg2 b62)
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b28 : v 28 := u3x2 h.g35.c3102 (neg2 b580) (neg2 b62)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b275 : ¬ v 275 := u14x1 (d5586 v h) b23 (neg2 b86) b222 (neg2 b65) b448 b224 b447 b221 b547 b220 (neg2 b6) (neg2 b8) (neg2 b3)
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b394 : v 394 := u5x4 h.g23.c2104 b7 b391 b392 b393
  have b402 : v 402 := u5x4 h.g24.c2126 b11 b399 b400 b401
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  exact u4x4 h.g5.c496 (neg2 b28) (neg2 b30) (neg2 b52) (neg2 b54)

theorem d5611 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 412 ∨ v 508 ∨ v 507 ∨ v 14 ∨ v 411 ∨ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b581 : v 581 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : ¬ v 412 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b311 : v 311 := u2x1 h.g35.c3106 (neg2 b581)
  have b299 : ¬ v 299 := u3x1 h.g35.c3111 (neg2 b581) b29
  have b413 : ¬ v 413 := u3x0 h.g24.c2188 (neg2 b311) b14
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  exact u2x2 h.g29.c2568 (neg2 b510) b347

theorem d5612 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 13 ∨ v 21 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b507 : ¬ v 507 := u9x0 (d5606 v h) b223 b224 (neg2 b86) b222 (neg2 b137) (neg2 b62) (neg2 b8) (neg2 b3)
  have b579 : ¬ v 579 := u8x0 (d5602 v h) b223 b224 (neg2 b86) (neg2 b137) b26 (neg2 b8) (neg2 b3)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b478 : ¬ v 478 := u15x0 (d5609 v h) b21 (neg2 b137) (neg2 b94) (neg2 b62) b27 (neg2 b6) b7 b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b73 : v 73 := u2x0 h.g10.c869 (neg2 b62)
  have b220 : ¬ v 220 := u2x0 h.g12.c1086 (neg2 b73)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b411 : ¬ v 411 := u14x0 (d5596 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b220 b210 b7 b10 (neg2 b8) (neg2 b3) (neg2 b2)
  have b100 : ¬ v 100 := u3x1 h.g13.c1191 (neg2 b244) b21
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b475 : ¬ v 475 := u13x0 (d5576 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b7 b26 b29 (neg2 b8) (neg2 b3) (neg2 b2)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b74 : v 74 := u2x0 h.g11.c1007 (neg2 b62)
  have b185 : ¬ v 185 := u2x0 h.g11.c948 (neg2 b74)
  have b67 : ¬ v 67 := u2x0 h.g7.c603 (neg2 b62)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b477 : ¬ v 477 := u16x1 (d5601 v h) b63 b21 (neg2 b137) (neg2 b94) (neg2 b62) b27 (neg2 b6) b7 b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b476 : v 476 := u4x1 h.g27.c2409 b475 b477 b478
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b221 : ¬ v 221 := u2x0 h.g12.c1087 b80
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b448 : ¬ v 448 := u2x0 h.g26.c2326 b61
  have b20 : v 20 := u6x0 h.g12.c1098 b220 b221 b222 b223 b224
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 (d4710 v h) (neg2 b172) b17
  have b69 : ¬ v 69 := u3x0 h.g7.c624 (neg2 b86) b17
  have b371 : v 371 := u2x0 h.g22.c2023 b59
  have b400 : ¬ v 400 := u2x0 h.g24.c2118 b59
  have b378 : v 378 := u3x0 (d4088 v h) b69 (neg2 b172)
  have b68 : v 68 := u4x2 (d4331 v h) (neg2 b137) b69 b67
  have b447 : ¬ v 447 := u2x0 h.g26.c2325 (neg2 b371)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b186 : ¬ v 186 := u2x0 h.g11.c949 b79
  have b399 : ¬ v 399 := u2x0 h.g24.c2117 (neg2 b380)
  have b187 : v 187 := u6x3 h.g11.c960 b27 b185 b186 b188 b189
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b580 : ¬ v 580 := u19x0 (d5610 v h) (neg2 b30) b399 b391 b447 b400 b448 (neg2 b476) b547 b23 (neg2 b13) b224 (neg2 b86) b222 (neg2 b62) (neg2 b6) b7 (neg2 b8) (neg2 b3)
  have b581 : ¬ v 581 := u8x0 (d5611 v h) b412 b508 b507 b14 b411 b29 b10
  have b582 : v 582 := u5x4 h.g35.c3081 (neg2 b94) b579 b580 b581
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g24.c2186 (neg2 b413) b10
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5613 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 21 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 62 ∨ v 27 ∨ ¬ v 6 ∨ v 7 ∨ v 26 ∨ v 29 ∨ v 10 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b478 : ¬ v 478 := u15x0 (d5609 v h) b21 (neg2 b137) (neg2 b94) (neg2 b62) b27 (neg2 b6) b7 b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b475 : ¬ v 475 := u13x0 (d5576 v h) b224 b214 (neg2 b18) b222 b212 (neg2 b172) b7 b26 b29 (neg2 b8) (neg2 b3) (neg2 b2)
  have b477 : ¬ v 477 := u16x0 (d5604 v h) b476 b21 (neg2 b137) (neg2 b94) (neg2 b62) b27 (neg2 b6) b7 b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d5614 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 7 ∨ v 26 ∨ v 29 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u9x0 (d5583 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b170 : ¬ v 170 := u2x0 h.g10.c879 (neg2 b62)
  have b206 : ¬ v 206 := u2x0 h.g11.c1029 (neg2 b62)
  have b242 : ¬ v 242 := u4x0 (d5025 v h) b206 b170 b29
  have b139 : ¬ v 139 := u2x0 (d4803 v h) b170
  have b57 : v 57 := u2x0 h.g7.c593 (neg2 b62)
  have b210 : ¬ v 210 := u2x0 h.g12.c1058 (neg2 b57)
  have b240 : ¬ v 240 := u2x0 h.g13.c1155 (neg2 b62)
  have b135 : ¬ v 135 := u2x0 h.g8.c741 (neg2 b62)
  have b27 : ¬ v 27 := u9x0 (d5569 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b6 : v 6 := u9x0 (d5538 v h) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b10 : ¬ v 10 := u6x0 (d5468 v h) (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b173 : ¬ v 173 := u3x0 h.g10.c908 (neg2 b94) b27
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b136 : ¬ v 136 := u10x0 (d5593 v h) (neg2 b94) b7 b26 b29 (neg2 b9) (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b171 : ¬ v 171 := u2x1 h.g41.c3718 (neg2 b137)
  have b241 : ¬ v 241 := u2x1 h.g41.c3798 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b172 : v 172 := u4x0 (d4831 v h) b173 b170 b171
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b101 : ¬ v 101 := u3x1 h.g13.c1192 (neg2 b244) b29
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b476 : v 476 := u15x0 (d5613 v h) b21 (neg2 b137) (neg2 b94) (neg2 b62) b27 (neg2 b6) b7 b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b80 : ¬ v 80 := u2x1 h.g27.c2426 (neg2 b476)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b211 : ¬ v 211 := u2x0 h.g12.c1059 b80
  have b13 : ¬ v 13 := u16x1 (d5612 v h) b63 b21 (neg2 b137) (neg2 b94) (neg2 b62) b27 (neg2 b6) b7 b26 b29 b10 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  have b213 : v 213 := u6x4 h.g12.c1070 b7 b210 b211 b212 b214
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d5615 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 507 ∨ v 443 ∨ v 508 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b341 : v 341 := u2x1 h.g28.c2442 (neg2 b478)
  have b347 : ¬ v 347 := u3x1 h.g28.c2446 (neg2 b478) b29
  have b446 : ¬ v 446 := u3x0 h.g26.c2319 (neg2 b341) b20
  have b510 : ¬ v 510 := u2x0 h.g29.c2568 b347
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b509 : v 509 := u4x2 h.g29.c2535 b507 b508 b510
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d5616 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 20 ∨ v 21 ∨ v 444 ∨ v 507 ∨ v 443 ∨ v 508 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b299 : ¬ v 299 := u3x1 h.g28.c2438 (neg2 b477) b29
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b347 : ¬ v 347 := u3x1 h.g26.c2320 (neg2 b446) b21
  exact u2x2 h.g29.c2568 (neg2 b510) b347

end Cached8101.AsymSevenEight
