import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup39

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d17570 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 44 ∨ v 60 ∨ v 18 ∨ ¬ v 365 ∨ ¬ v 9 ∨ v 410 ∨ v 59 ∨ v 429 ∨ ¬ v 382 ∨ ¬ v 379 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b329 : ¬ v 329 := u3x1 h.g32.c2778 (neg2 b550) b18
  have b24 : v 24 := u3x2 h.g32.c2783 (neg2 b550) (neg2 b365)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b16 : v 16 := u5x3 (d9924 v h) b60 (neg2 b382) b442 b441
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17571 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 18 ∨ ¬ v 365 ∨ ¬ v 275 ∨ ¬ v 9 ∨ v 410 ∨ ¬ v 68 ∨ v 17 ∨ v 429 ∨ ¬ v 382 ∨ ¬ v 379 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b550 : ¬ v 550 := u12x0 (d17570 v h) (neg2 b44) b60 b18 (neg2 b365) (neg2 b9) b410 b59 b429 (neg2 b382) (neg2 b379) (neg2 b20)
  have b578 : v 578 := u7x2 (d15522 v h) b17 b550 (neg2 b275) b576 b548 (neg2 b68)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b16 : v 16 := u5x3 (d9924 v h) b60 (neg2 b382) b442 b441
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17572 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 275 ∨ ¬ v 68 ∨ v 17 ∨ v 21 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  exact u7x7 (d15522 v h) b17 b550 b578 (neg2 b275) b576 b548 (neg2 b68)

theorem d17573 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 18 ∨ v 538 ∨ ¬ v 44 ∨ v 63 ∨ ¬ v 382 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  exact u2x2 h.g30.c2648 (neg2 b537) b48

theorem d17574 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 44 ∨ v 518 ∨ ¬ v 275 ∨ ¬ v 9 ∨ v 410 ∨ ¬ v 68 ∨ v 17 ∨ v 63 ∨ v 429 ∨ ¬ v 382 ∨ ¬ v 379 ∨ ¬ v 376 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b538 : ¬ v 538 := u2x0 h.g30.c2650 (neg2 b365)
  have b18 : v 18 := u12x1 (d17571 v h) (neg2 b44) (neg2 b365) (neg2 b275) (neg2 b9) b410 (neg2 b68) b17 b429 (neg2 b382) (neg2 b379) (neg2 b444)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b24 : ¬ v 24 := u8x0 (d17573 v h) (neg2 b34) (neg2 b18) b538 (neg2 b44) b63 (neg2 b382) (neg2 b20)
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  exact u7x7 (d15522 v h) b17 b550 b578 (neg2 b275) b576 b548 (neg2 b68)

theorem d17575 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 550 ∨ v 614 ∨ ¬ v 44 ∨ v 534 ∨ ¬ v 33 ∨ v 417 ∨ v 63 ∨ ¬ v 299 ∨ ¬ v 379 ∨ ¬ v 381 ∨ v 583 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b329 : ¬ v 329 := u3x1 h.g32.c2778 (neg2 b550) b18
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b47 : v 47 := u8x0 (d15714 v h) b534 b438 b63 (neg2 b3) (neg2 b381) b60 (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c385 (neg2 b20) (neg2 b44) (neg2 b47)
  have b586 : v 586 := u9x3 (d15729 v h) (neg2 b62) (neg2 b299) b614 b36 b37 b583 b242 b241
  have b359 : ¬ v 359 := u3x1 h.g32.c2782 (neg2 b550) b23
  exact u2x2 h.g36.c3155 (neg2 b586) b359

theorem d17576 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 68 ∨ v 17 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b21 : ¬ v 21 := u4x0 (d17569 v h) (neg2 b58) (neg2 b378) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b509 : v 509 := u4x0 (d17539 v h) (neg2 b58) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b347 : ¬ v 347 := u6x0 (d17572 v h) (neg2 b275) (neg2 b68) b17 b21 (neg2 b444)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b365 : ¬ v 365 := u14x0 (d17574 v h) (neg2 b44) b518 (neg2 b275) (neg2 b9) b410 (neg2 b68) b17 b63 b429 (neg2 b382) (neg2 b379) (neg2 b376) (neg2 b444)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b102 : ¬ v 102 := u5x3 (d17465 v h) b614 (neg2 b374) (neg2 b509) b612
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u3x2 (d10756 v h) b36 (neg2 b95)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b18 : v 18 := u13x0 (d17575 v h) (neg2 b550) b614 (neg2 b44) b534 (neg2 b33) b417 b63 (neg2 b299) (neg2 b379) (neg2 b381) b583 b36
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b586 : v 586 := u9x3 (d15729 v h) (neg2 b62) (neg2 b299) b614 b36 b37 b583 b242 b241
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b23 : v 23 := u3x2 h.g32.c2782 (neg2 b550) (neg2 b359)
  have b13 : v 13 := u7x1 (d10984 v h) (neg2 b58) (neg2 b23) b7 (neg2 b20) b323 b59
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d17577 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 17 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b21 : ¬ v 21 := u4x0 (d17569 v h) (neg2 b58) (neg2 b378) b36
  have b509 : v 509 := u4x0 (d17539 v h) (neg2 b58) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b323 : v 323 := u6x0 (d17576 v h) (neg2 b68) b17 (neg2 b58) (neg2 b378) b36
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  exact u7x7 (d16503 v h) (neg2 b299) b578 b550 b576 b548 b21 (neg2 b68)

theorem d17578 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b21 : ¬ v 21 := u4x0 (d17569 v h) (neg2 b58) (neg2 b378) b36
  have b509 : v 509 := u4x0 (d17539 v h) (neg2 b58) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b68 : ¬ v 68 := u5x0 (d17577 v h) b17 (neg2 b58) (neg2 b378) b36
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b614 : v 614 := u5x0 (d17465 v h) (neg2 b374) (neg2 b509) (neg2 b102) b612
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b442 : ¬ v 442 := u2x0 h.g26.c2272 (neg2 b365)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b409 : ¬ v 409 := u2x0 h.g24.c2144 b48
  have b441 : ¬ v 441 := u2x0 h.g25.c2270 b48
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  have b16 : v 16 := u5x3 (d9924 v h) b60 (neg2 b382) b442 b441
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17579 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 365 ∨ v 18 ∨ ¬ v 33 ∨ ¬ v 9 ∨ v 410 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 17 ∨ v 21 ∨ ¬ v 299 ∨ ¬ v 382 ∨ ¬ v 379 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b538 : ¬ v 538 := u2x0 h.g30.c2650 (neg2 b365)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b550 : ¬ v 550 := u12x0 (d17570 v h) (neg2 b44) b60 b18 (neg2 b365) (neg2 b9) b410 b59 b429 (neg2 b382) (neg2 b379) (neg2 b20)
  have b578 : v 578 := u7x1 (d16503 v h) (neg2 b299) b550 b576 b548 b21 (neg2 b68)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  exact u2x2 h.g30.c2648 (neg2 b537) b48

theorem d17580 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 18 ∨ v 323 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b509 : v 509 := u4x0 (d17539 v h) (neg2 b58) (neg2 b378) b36
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b17 : v 17 := u4x0 (d17578 v h) (neg2 b58) (neg2 b378) b36
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b21 : ¬ v 21 := u4x0 (d17569 v h) (neg2 b58) (neg2 b378) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b614 : v 614 := u5x0 (d17465 v h) (neg2 b374) (neg2 b509) (neg2 b102) b612
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b44 : ¬ v 44 := u14x0 (d17579 v h) (neg2 b365) b18 (neg2 b33) (neg2 b9) b410 (neg2 b68) b59 (neg2 b17) b21 (neg2 b299) (neg2 b382) (neg2 b379) (neg2 b444)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  have b526 : v 526 := u5x3 (d9985 v h) (neg2 b62) (neg2 b378) b36 b525
  have b49 : ¬ v 49 := u7x3 (d10839 v h) (neg2 b20) b63 b525 (neg2 b17) (neg2 b33) (neg2 b378)
  have b347 : v 347 := u2x1 h.g30.c2616 (neg2 b526)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b37 : v 37 := u5x0 (d17377 v h) (neg2 b299) (neg2 b347) (neg2 b102) b612
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33) (neg2 b37)

theorem d17581 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 323 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b509 : v 509 := u4x0 (d17539 v h) (neg2 b58) (neg2 b378) b36
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b17 : v 17 := u4x0 (d17578 v h) (neg2 b58) (neg2 b378) b36
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b21 : ¬ v 21 := u4x0 (d17569 v h) (neg2 b58) (neg2 b378) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b102 : ¬ v 102 := u6x0 (d17580 v h) b18 b323 (neg2 b58) (neg2 b378) b36
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u3x2 (d10756 v h) b36 (neg2 b95)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b347 : ¬ v 347 := u6x3 (d4225 v h) b21 (neg2 b86) b548 (neg2 b299) b547
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b365 : ¬ v 365 := u12x4 (d17570 v h) (neg2 b550) (neg2 b44) b60 b18 (neg2 b9) b410 b59 b429 (neg2 b382) (neg2 b379) (neg2 b20)
  have b614 : v 614 := u13x2 (d17575 v h) b18 (neg2 b550) (neg2 b44) b534 (neg2 b33) b417 b63 (neg2 b299) (neg2 b379) (neg2 b381) b583 b36
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d17582 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 323 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b509 : v 509 := u4x0 (d17539 v h) (neg2 b58) (neg2 b378) b36
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b17 : v 17 := u4x0 (d17578 v h) (neg2 b58) (neg2 b378) b36
  have b18 : v 18 := u5x0 (d17581 v h) b323 (neg2 b58) (neg2 b378) b36
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b6 : v 6 := u5x1 (d10427 v h) (neg2 b61) b414 b413 b411
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b526 : ¬ v 526 := u7x0 (d16560 v h) (neg2 b275) (neg2 b17) (neg2 b20) (neg2 b68) (neg2 b60) (neg2 b18)
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b44)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d17583 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b17 : v 17 := u4x0 (d17578 v h) (neg2 b58) (neg2 b378) b36
  have b509 : v 509 := u4x0 (d17539 v h) (neg2 b58) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b584 : ¬ v 584 := u3x0 h.g36.c3143 (neg2 b62) b36
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b33 : v 33 := u3x2 h.g29.c2561 (neg2 b509) (neg2 b275)
  have b18 : v 18 := u5x0 (d17581 v h) b323 (neg2 b58) (neg2 b378) b36
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b414 : v 414 := u5x0 (d17582 v h) b323 (neg2 b58) (neg2 b378) b36
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b102 : ¬ v 102 := u5x3 (d17465 v h) b614 (neg2 b374) (neg2 b509) b612
  have b37 : v 37 := u9x5 (d15729 v h) (neg2 b62) (neg2 b299) b614 b586 b36 b583 b242 b241
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  exact u5x5 (d10812 v h) (neg2 b374) (neg2 b37) (neg2 b39) (neg2 b299) (neg2 b311)

theorem d17584 (v : Nat → Prop) (h : Inputs v) : v 614 ∨ ¬ v 3 ∨ ¬ v 33 ∨ ¬ v 102 ∨ v 60 ∨ ¬ v 509 ∨ ¬ v 382 ∨ ¬ v 379 ∨ v 612 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : ¬ v 614 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b441 : ¬ v 441 := u2x0 h.g25.c2269 (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b442 : v 442 := u5x2 (d9924 v h) b60 (neg2 b382) b16 b441
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  have b56 : v 56 := u2x1 h.g26.c2273 (neg2 b442)
  exact u4x4 h.g6.c557 (neg2 b37) (neg2 b40) (neg2 b53) (neg2 b56)

theorem d17585 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 44 ∨ v 538 ∨ ¬ v 33 ∨ ¬ v 17 ∨ v 63 ∨ ¬ v 382 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b48 : ¬ v 48 := u4x3 h.g4.c386 (neg2 b20) (neg2 b24) (neg2 b44)
  have b537 : v 537 := u5x4 (d9996 v h) b63 (neg2 b382) b40 b538
  exact u2x2 h.g30.c2648 (neg2 b537) b48

theorem d17586 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 365 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 299 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b578 : ¬ v 578 := u3x0 h.g35.c3080 (neg2 b365) b24
  exact u7x7 (d16503 v h) (neg2 b299) b578 b550 b576 b548 b21 (neg2 b68)

theorem d17588 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 614 ∨ ¬ v 102 ∨ v 60 ∨ v 514 ∨ v 418 ∨ v 63 ∨ ¬ v 509 ∨ ¬ v 382 ∨ ¬ v 379 ∨ v 612 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  exact u9x9 (d17584 v h) b614 (neg2 b3) (neg2 b33) (neg2 b102) b60 (neg2 b509) (neg2 b382) (neg2 b379) b612

theorem d17589 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 299 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  exact u7x7 (d16503 v h) (neg2 b299) b578 b550 b576 b548 b21 (neg2 b68)

theorem d17590 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 614 ∨ v 41 ∨ ¬ v 44 ∨ ¬ v 33 ∨ v 534 ∨ v 514 ∨ v 418 ∨ v 21 ∨ ¬ v 509 ∨ ¬ v 382 ∨ v 547 ∨ ¬ v 379 ∨ ¬ v 381 ∨ v 583 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b417 : ¬ v 417 := u2x0 h.g25.c2204 b41
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b102 : ¬ v 102 := u11x2 (d17588 v h) b41 b614 b60 b514 b418 b63 (neg2 b509) (neg2 b382) (neg2 b379) b612
  have b550 : ¬ v 550 := u13x1 (d17575 v h) b18 b614 (neg2 b44) b534 (neg2 b33) b417 b63 (neg2 b299) (neg2 b379) (neg2 b381) b583 b36
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b86 : ¬ v 86 := u6x2 (d10150 v h) b21 (neg2 b299) b548 b547 b550
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u3x2 (d10756 v h) b36 (neg2 b95)
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d17591 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b583 : ¬ v 583 := u3x0 h.g35.c3134 (neg2 b378) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b509 : v 509 := u4x0 (d17539 v h) (neg2 b58) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b21 : ¬ v 21 := u4x0 (d17569 v h) (neg2 b58) (neg2 b378) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : v 17 := u4x0 (d17578 v h) (neg2 b58) (neg2 b378) b36
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b323 : v 323 := u4x0 (d17583 v h) (neg2 b58) (neg2 b378) b36
  have b418 : ¬ v 418 := u2x0 h.g25.c2206 (neg2 b323)
  have b514 : ¬ v 514 := u2x0 h.g29.c2584 (neg2 b323)
  have b347 : ¬ v 347 := u5x0 (d17589 v h) (neg2 b68) b21 (neg2 b299) (neg2 b444)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b33 : v 33 := u8x5 (d14825 v h) b347 b63 b36 (neg2 b378) (neg2 b20) (neg2 b62) (neg2 b17)
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b24 : ¬ v 24 := u8x0 (d17585 v h) (neg2 b44) b538 (neg2 b33) (neg2 b17) b63 (neg2 b382) (neg2 b20)
  have b365 : ¬ v 365 := u6x1 (d17586 v h) b24 (neg2 b68) b21 (neg2 b299) (neg2 b444)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b18 : v 18 := u16x0 (d17590 v h) b614 b41 (neg2 b44) (neg2 b33) b534 b514 b418 b21 (neg2 b509) (neg2 b382) b547 (neg2 b379) (neg2 b381) b583 b36
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  exact u5x5 (d9976 v h) b63 (neg2 b376) b34 b517 b518

theorem d17592 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 379 ∨ ¬ v 317 ∨ v 18 ∨ v 323 ∨ ¬ v 347 ∨ ¬ v 21 ∨ v 243 ∨ ¬ v 69 ∨ ¬ v 378 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b15 : v 15 := u3x2 h.g23.c2063 (neg2 b374) (neg2 b317)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b277 : v 277 := u8x7 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276
  have b16 : ¬ v 16 := u7x1 (d17492 v h) b45 (neg2 b15) b60 b59 (neg2 b379) (neg2 b347)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b82 : v 82 := u2x1 h.g15.c1304 (neg2 b277)
  have b413 : ¬ v 413 := u3x0 h.g24.c2189 (neg2 b317) b16
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u6x6 (d12721 v h) b414 b373 (neg2 b82) b413 (neg2 b137) (neg2 b69)

theorem d17593 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 317 ∨ v 18 ∨ v 323 ∨ ¬ v 347 ∨ ¬ v 21 ∨ v 243 ∨ ¬ v 69 ∨ ¬ v 378 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b45 : v 45 := u11x0 (d17592 v h) (neg2 b379) (neg2 b317) b18 b323 (neg2 b347) (neg2 b21) b243 (neg2 b69) (neg2 b378) (neg2 b444)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2109 (neg2 b397)
  have b411 : ¬ v 411 := u4x3 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b374)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  exact u12x12 (d17493 v h) (neg2 b317) (neg2 b413) b426 b60 b394 (neg2 b374) b59 (neg2 b379) (neg2 b347) (neg2 b21) (neg2 b378) (neg2 b20)

theorem d17594 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ ¬ v 380 ∨ v 375 ∨ ¬ v 21 ∨ v 373 ∨ v 243 ∨ v 113 ∨ v 17 ∨ v 58 ∨ ¬ v 378 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  exact u2x2 h.g7.c667 (neg2 b114) b98

theorem d17595 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 18 ∨ v 375 ∨ v 364 ∨ v 509 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b374 : v 374 := u11x0 (d17594 v h) (neg2 b380) b375 (neg2 b21) b373 b243 b113 b17 b58 (neg2 b378) (neg2 b20)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b14 : v 14 := u6x0 (d10107 v h) (neg2 b85) b364 (neg2 b359) b361 b360
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d17596 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 323 ∨ v 364 ∨ v 509 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b379 : v 379 := u8x0 (d17595 v h) b18 b375 b364 b509 (neg2 b21) (neg2 b378) b36
  have b317 : ¬ v 317 := u10x1 (d17593 v h) (neg2 b379) b18 b323 (neg2 b347) (neg2 b21) b243 (neg2 b69) (neg2 b378) (neg2 b444)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b24 : v 24 := u10x0 (d12490 v h) (neg2 b37) b398 (neg2 b40) (neg2 b379) b576 (neg2 b444) b17 (neg2 b365) (neg2 b93)
  exact u4x4 h.g4.c361 (neg2 b21) (neg2 b24) (neg2 b37) (neg2 b40)

theorem d17597 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 379 ∨ ¬ v 18 ∨ v 386 ∨ v 398 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d17598 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 18 ∨ v 394 ∨ v 386 ∨ v 398 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b44 : ¬ v 44 := u9x0 (d17597 v h) (neg2 b379) (neg2 b18) b386 b398 (neg2 b21) b59 (neg2 b376) (neg2 b20)
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b42 : v 42 := u2x1 h.g23.c2078 (neg2 b385)
  exact u4x4 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b42) (neg2 b45)

theorem d17599 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 52 ∨ v 509 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b18 : v 18 := u7x0 (d17596 v h) b323 b364 b509 (neg2 b21) (neg2 b378) b36
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b379 : ¬ v 379 := u10x0 (d17598 v h) (neg2 b18) b394 b386 b398 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b26 : ¬ v 26 := u5x2 (d12489 v h) (neg2 b63) (neg2 b444) (neg2 b476) (neg2 b18)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  exact u3x3 h.g8.c766 (neg2 b137) (neg2 b90) b50

theorem d17600 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 52 ∨ v 509 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b323 : v 323 := u6x0 (d17599 v h) (neg2 b52) b509 (neg2 b21) (neg2 b378) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b430 : ¬ v 430 := u2x0 h.g25.c2239 (neg2 b347)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b325 : v 325 := u7x6 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b441 : ¬ v 441 := u2x0 h.g25.c2268 b281
  have b83 : v 83 := u2x1 h.g19.c1676 (neg2 b325)
  have b411 : ¬ v 411 := u2x0 h.g24.c2165 (neg2 b83)
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  have b382 : v 382 := u2x0 h.g37.c3254 (neg2 b83)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b24 : ¬ v 24 := u8x0 (d17496 v h) (neg2 b10) b441 b60 (neg2 b52) (neg2 b382) (neg2 b21) (neg2 b20)
  have b614 : ¬ v 614 := u5x4 (d12463 v h) b508 b507 (neg2 b414) b509
  have b317 : ¬ v 317 := u6x1 (d10205 v h) b24 b576 b578 b575 (neg2 b93)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d17601 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 509 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b323 : v 323 := u6x0 (d17599 v h) (neg2 b52) b509 (neg2 b21) (neg2 b378) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b18 : v 18 := u6x0 (d17600 v h) (neg2 b52) b509 (neg2 b21) (neg2 b378) b36
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d17602 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 323 ∨ v 509 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b52 : ¬ v 52 := u5x0 (d17601 v h) b509 (neg2 b21) (neg2 b378) b36
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b37 : v 37 := u5x0 (d17377 v h) (neg2 b299) (neg2 b347) (neg2 b102) b612
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b364 : v 364 := u7x2 (d17596 v h) b18 b323 b509 (neg2 b21) (neg2 b378) b36
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b39 : v 39 := u3x2 h.g22.c1975 (neg2 b364) (neg2 b102)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c360 (neg2 b21) (neg2 b37) (neg2 b39)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : v 411 := u4x3 (d10417 v h) b60 b414 b413
  exact u3x3 h.g24.c2171 (neg2 b411) (neg2 b381) b14

theorem d17603 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 509 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b52 : ¬ v 52 := u5x0 (d17601 v h) b509 (neg2 b21) (neg2 b378) b36
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b18 : v 18 := u6x0 (d17602 v h) b323 b509 (neg2 b21) (neg2 b378) b36
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d17604 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b52 : ¬ v 52 := u5x0 (d17601 v h) b509 (neg2 b21) (neg2 b378) b36
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b323 : v 323 := u5x0 (d17603 v h) b509 (neg2 b21) (neg2 b378) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b379 : ¬ v 379 := u5x1 (d9720 v h) b59 b9 b397 b398
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b380 : ¬ v 380 := u11x1 (d17594 v h) b374 b375 (neg2 b21) b373 b243 b113 b17 b58 (neg2 b378) (neg2 b20)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  exact u5x5 (d14913 v h) (neg2 b64) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)

theorem d17605 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 18 ∨ v 323 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b509 : v 509 := u4x0 (d17604 v h) (neg2 b21) (neg2 b378) b36
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b275 : v 275 := u2x1 h.g23.c2098 (neg2 b393)
  have b614 : v 614 := u5x0 (d17465 v h) (neg2 b374) (neg2 b509) (neg2 b102) b612
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b382 : ¬ v 382 := u8x6 (d17540 v h) (neg2 b24) b410 (neg2 b9) (neg2 b44) b59 (neg2 b21) (neg2 b20)
  have b277 : v 277 := u8x7 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276
  have b82 : ¬ v 82 := u2x1 h.g37.c3253 b382
  exact u2x2 h.g15.c1304 (neg2 b277) b82

theorem d17606 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 323 ∨ ¬ v 299 ∨ ¬ v 21 ∨ v 243 ∨ v 113 ∨ v 17 ∨ v 58 ∨ ¬ v 378 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b379 : ¬ v 379 := u5x1 (d9720 v h) b59 b9 b397 b398
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b380 : ¬ v 380 := u11x1 (d17594 v h) b374 b375 (neg2 b21) b373 b243 b113 b17 b58 (neg2 b378) (neg2 b20)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  exact u5x5 (d14913 v h) (neg2 b64) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)

theorem d17607 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b509 : v 509 := u4x0 (d17604 v h) (neg2 b21) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b9 : v 9 := u10x0 (d17606 v h) b323 (neg2 b299) (neg2 b21) b243 b113 b17 b58 (neg2 b378) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b18 : v 18 := u6x1 (d17605 v h) (neg2 b9) b323 (neg2 b21) (neg2 b378) b36
  have b2 : v 2 := u9x4 (d17212 v h) b59 b394 b386 (neg2 b18) b7 (neg2 b378) (neg2 b20) (neg2 b376)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d17608 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ ¬ v 379 ∨ v 374 ∨ ¬ v 299 ∨ ¬ v 21 ∨ v 373 ∨ ¬ v 378 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d17609 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 379 ∨ v 18 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b509 : v 509 := u4x0 (d17604 v h) (neg2 b21) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b323 : v 323 := u4x0 (d17607 v h) (neg2 b21) (neg2 b378) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u8x0 (d17608 v h) (neg2 b379) b374 (neg2 b299) (neg2 b21) b373 (neg2 b378) (neg2 b20)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b53 : ¬ v 53 := u4x3 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b10 : v 10 := u5x2 (d9912 v h) b60 (neg2 b379) b430 b429
  have b365 : ¬ v 365 := u5x0 (d15839 v h) (neg2 b10) (neg2 b9) (neg2 b375) (neg2 b414)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d17610 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 18 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b323 : v 323 := u4x0 (d17607 v h) (neg2 b21) (neg2 b378) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b509 : v 509 := u4x0 (d17604 v h) (neg2 b21) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b9 : ¬ v 9 := u6x0 (d17609 v h) (neg2 b379) b18 (neg2 b21) (neg2 b378) b36
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b8 : v 8 := u5x2 (d9909 v h) (neg2 b62) (neg2 b378) b426 b425
  have b54 : ¬ v 54 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b434 : ¬ v 434 := u2x0 h.g25.c2251 b54
  have b81 : v 81 := u9x0 (d6796 v h) b247 b252 b95 (neg2 b62) (neg2 b7) b10 b9 (neg2 b8)
  have b380 : ¬ v 380 := u5x1 (d9916 v h) b60 b12 b434 b433
  exact u2x2 h.g30.c2658 b380 (neg2 b81)

theorem d17611 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b509 : v 509 := u4x0 (d17604 v h) (neg2 b21) (neg2 b378) b36
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b323 : v 323 := u4x0 (d17607 v h) (neg2 b21) (neg2 b378) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b39 : v 39 := u3x2 h.g29.c2566 (neg2 b509) (neg2 b311)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b379 : ¬ v 379 := u5x0 (d17610 v h) b18 (neg2 b21) (neg2 b378) b36
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b82 : ¬ v 82 := u2x1 h.g29.c2533 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b316 : v 316 := u6x2 (d10051 v h) b14 (neg2 b85) b312 b313 (neg2 b311)
  have b328 : v 328 := u7x4 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b324 b325
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b199 : ¬ v 199 := u2x0 h.g11.c986 (neg2 b103)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b41 : v 41 := u3x2 h.g19.c1704 (neg2 b328) (neg2 b103)
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g6.c510 (neg2 b33) (neg2 b39) (neg2 b41)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  exact u2x2 h.g11.c984 (neg2 b198) b47

theorem d17612 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 18 ∨ v 393 ∨ v 385 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b50 : v 50 := u2x1 h.g23.c2081 (neg2 b386)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d17613 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 18 ∨ v 393 ∨ v 385 ∨ ¬ v 21 ∨ v 59 ∨ ¬ v 376 ∨ ¬ v 378 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b394 : ¬ v 394 := u2x0 h.g23.c2103 b52
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b7 : v 7 := u5x4 (d9718 v h) b59 (neg2 b378) b393 b394
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d17614 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b509 : v 509 := u4x0 (d17604 v h) (neg2 b21) (neg2 b378) b36
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b323 : v 323 := u4x0 (d17607 v h) (neg2 b21) (neg2 b378) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b18 : v 18 := u4x0 (d17611 v h) (neg2 b21) (neg2 b378) b36
  have b9 : ¬ v 9 := u9x0 (d17612 v h) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)
  have b53 : ¬ v 53 := u9x0 (d17613 v h) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)
  have b398 : ¬ v 398 := u2x0 h.g24.c2114 b53
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b379 : ¬ v 379 := u5x1 (d9720 v h) b59 b9 b397 b398
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b83 : ¬ v 83 := u2x1 h.g29.c2534 b379
  have b26 : ¬ v 26 := u5x2 (d12489 v h) (neg2 b63) (neg2 b444) (neg2 b476) (neg2 b18)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  exact u7x7 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324 b325

theorem d17615 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 375 ∨ ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 379 ∨ v 373 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u5x0 (d10305 v h) (neg2 b378) b374 b375 b373
  have b9 : v 9 := u5x0 (d10306 v h) (neg2 b379) b374 b375 b373
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d17616 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 18 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u3x0 (d17614 v h) (neg2 b378) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b10 : v 10 := u8x0 (d15055 v h) b576 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b25 : ¬ v 25 := u11x7 (d15724 v h) (neg2 b3) b184 b194 b21 (neg2 b173) b192 b182 (neg2 b10) (neg2 b444) (neg2 b33)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b374 : v 374 := u7x0 (d17615 v h) b375 (neg2 b8) (neg2 b10) (neg2 b379) b373 (neg2 b378)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b411 : ¬ v 411 := u4x3 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b374)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b525 : v 525 := u10x8 (d16270 v h) (neg2 b3) b576 (neg2 b8) (neg2 b93) (neg2 b275) b63 b21 (neg2 b20) (neg2 b378)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b34 : v 34 := u9x4 (d13822 v h) b508 b612 b347 b37 (neg2 b102) b411 b507 b60
  have b9 : v 9 := u5x0 (d10590 v h) b375 b373 (neg2 b299) (neg2 b379)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b540 : v 540 := u8x2 (d7638 v h) (neg2 b275) b580 (neg2 b84) b25 b13 (neg2 b94) b1
  exact u3x3 h.g31.c2681 (neg2 b540) (neg2 b61) b5

theorem d17617 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u3x0 (d17614 v h) (neg2 b378) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b10 : v 10 := u8x0 (d15055 v h) b576 b508 (neg2 b379) b21 b507 b18 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u11x7 (d15724 v h) (neg2 b3) b184 b194 b21 (neg2 b173) b192 b182 (neg2 b10) (neg2 b444) (neg2 b33)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b375 : v 375 := u4x0 (d17616 v h) b18 (neg2 b378) b36
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u4x3 (d12480 v h) (neg2 b375) (neg2 b137) (neg2 b69)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b7 : ¬ v 7 := u5x2 (d16337 v h) (neg2 b347) (neg2 b414) (neg2 b375) (neg2 b8)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  exact u6x6 (d9856 v h) b80 (neg2 b57) b7 b213 b212 b214

theorem d17618 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b18 : v 18 := u3x0 (d17617 v h) (neg2 b378) b36
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b21 : ¬ v 21 := u3x0 (d17614 v h) (neg2 b378) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b374 : v 374 := u7x0 (d16359 v h) b373 (neg2 b378) b375 (neg2 b20) (neg2 b376) (neg2 b18)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b526 : ¬ v 526 := u2x0 h.g30.c2616 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b525 : v 525 := u5x4 (d9985 v h) (neg2 b62) (neg2 b378) b36 b526
  have b614 : v 614 := u5x0 (d17465 v h) (neg2 b374) (neg2 b509) (neg2 b102) b612
  have b44 : v 44 := u2x1 h.g30.c2615 (neg2 b525)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b39 : v 39 := u6x0 (d12628 v h) b576 (neg2 b614) b575 (neg2 b509) (neg2 b93)
  have b42 : ¬ v 42 := u4x2 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b44)
  have b24 : v 24 := u3x2 h.g35.c3080 (neg2 b578) (neg2 b365)
  have b385 : ¬ v 385 := u2x0 h.g23.c2078 b42
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d17619 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u3x0 h.g29.c2547 (neg2 b378) b36
  have b58 : ¬ v 58 := u3x0 (d17591 v h) (neg2 b378) b36
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b21 : ¬ v 21 := u3x0 (d17614 v h) (neg2 b378) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b18 : v 18 := u3x0 (d17617 v h) (neg2 b378) b36
  have b323 : v 323 := u3x0 (d17618 v h) (neg2 b378) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  have b34 : v 34 := u8x2 (d13775 v h) b299 b36 b63 (neg2 b378) (neg2 b18) (neg2 b20) (neg2 b376)
  have b375 : v 375 := u7x3 (d16359 v h) b374 b373 (neg2 b378) (neg2 b20) (neg2 b376) (neg2 b18)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b526 : v 526 := u5x3 (d9985 v h) (neg2 b62) (neg2 b378) b36 b525
  have b9 : v 9 := u3x2 h.g23.c2068 (neg2 b375) (neg2 b347)
  have b52 : v 52 := u2x1 h.g30.c2618 (neg2 b526)
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b2 : v 2 := u5x4 (d9714 v h) b59 (neg2 b376) b385 b386
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b13 : v 13 := u6x0 (d10131 v h) (neg2 b311) b542 b540 b539 (neg2 b84)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d17620 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 379 ∨ v 18 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b411 : ¬ v 411 := u7x0 (d14920 v h) (neg2 b380) (neg2 b10) (neg2 b379) b373 (neg2 b137) (neg2 b69)
  exact u12x12 (d14900 v h) b26 (neg2 b94) b411 b576 b580 (neg2 b29) b4 b544 (neg2 b21) b579 b18 (neg2 b69)

theorem d17621 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 517 ∨ v 533 ∨ ¬ v 381 ∨ ¬ v 13 ∨ v 63 ∨ ¬ v 2 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inl z))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b39 : v 39 := u5x2 (d9992 v h) b63 (neg2 b381) b534 b533
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d17622 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 219 ∨ v 214 ∨ ¬ v 9 ∨ v 217 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d17623 (v : Nat → Prop) (h : Inputs v) : v 578 ∨ v 10 ∨ ¬ v 381 ∨ ¬ v 13 ∨ v 63 ∨ v 509 ∨ ¬ v 379 ∨ v 18 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : ¬ v 578 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b533 : ¬ v 533 := u2x0 h.g30.c2636 (neg2 b311)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b347 : ¬ v 347 := u2x1 h.g25.c2239 (neg2 b430)
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  have b39 : v 39 := u5x2 (d9992 v h) b63 (neg2 b381) b534 b533
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d17624 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 509 ∨ ¬ v 379 ∨ v 18 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u6x0 (d17620 v h) (neg2 b9) (neg2 b379) b18 (neg2 b21) b36
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b10 : ¬ v 10 := u7x0 (d17622 v h) b219 b214 (neg2 b9) b217 (neg2 b21) b36
  have b578 : v 578 := u9x0 (d17623 v h) b10 (neg2 b381) (neg2 b13) b63 b509 (neg2 b379) b18 b36
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b534 : ¬ v 534 := u2x0 h.g30.c2639 (neg2 b359)
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b47 : v 47 := u8x0 (d15714 v h) b534 b438 b63 (neg2 b3) (neg2 b381) b60 (neg2 b33)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b45 : ¬ v 45 := u4x2 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b47)
  exact u2x2 h.g25.c2237 (neg2 b429) b45

theorem d17625 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 184 ∨ v 18 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u9x1 (d13052 v h) (neg2 b33) b79 (neg2 b25) (neg2 b27) (neg2 b3) b192 b194 (neg2 b75)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d17626 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 379 ∨ v 323 ∨ v 18 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b280 : v 280 := u8x5 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b276 b277
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b100 : ¬ v 100 := u3x1 h.g15.c1329 (neg2 b280) b17
  have b46 : ¬ v 46 := u4x3 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b45)
  have b234 : ¬ v 234 := u2x0 h.g13.c1124 (neg2 b103)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b232 : ¬ v 232 := u2x0 h.g13.c1119 b46
  have b233 : v 233 := u6x2 (d9872 v h) b80 (neg2 b76) b234 b44 b232
  have b47 : v 47 := u2x1 h.g13.c1122 (neg2 b233)
  have b23 : ¬ v 23 := u4x1 h.g4.c388 (neg2 b21) (neg2 b45) (neg2 b47)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b25 : ¬ v 25 := u4x0 (d17625 v h) b184 b18 b36
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b29 : ¬ v 29 := u8x2 (d14973 v h) b98 b58 b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)
  have b101 : ¬ v 101 := u3x1 h.g15.c1330 (neg2 b280) b25
  have b347 : ¬ v 347 := u3x1 h.g35.c3119 (neg2 b582) b29
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b13 : ¬ v 13 := u8x4 (d17621 v h) b347 b517 b533 (neg2 b381) b63 (neg2 b2) (neg2 b376)
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b89 : ¬ v 89 := u5x0 (d7014 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b24 : v 24 := u7x0 (d11176 v h) (neg2 b578) b89 (neg2 b102) (neg2 b93) (neg2 b444) b319
  exact u4x4 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20) (neg2 b24)

theorem d17627 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 323 ∨ v 18 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b9 : v 9 := u6x0 (d17626 v h) (neg2 b379) b323 b18 (neg2 b21) b36
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u6x0 (d17620 v h) (neg2 b9) (neg2 b379) b18 (neg2 b21) b36
  have b509 : v 509 := u6x1 (d17624 v h) (neg2 b9) (neg2 b379) b18 (neg2 b21) b36
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b10 : ¬ v 10 := u7x0 (d17622 v h) b219 b214 (neg2 b9) b217 (neg2 b21) b36
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b304 : v 304 := u7x6 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b303
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b37 : v 37 := u3x2 h.g17.c1511 (neg2 b304) (neg2 b102)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  exact u3x3 h.g29.c2566 (neg2 b509) (neg2 b311) b39

theorem d17628 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 29 ∨ v 18 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b184 : ¬ v 184 := u2x0 h.g11.c944 (neg2 b99)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b25 : ¬ v 25 := u4x0 (d17625 v h) b184 b18 b36
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  exact u9x9 (d14705 v h) b378 b18 b36 (neg2 b75) (neg2 b33) b8 b25 b6 (neg2 b69)

theorem d17629 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 18 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b99 : ¬ v 99 := u5x0 (d17628 v h) (neg2 b29) b18 (neg2 b21) b36
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b26 : v 26 := u10x3 (d13384 v h) b99 b78 b18 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b25 : v 25 := u8x5 (d14973 v h) b98 b58 (neg2 b29) b118 (neg2 b21) (neg2 b62) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b25) (neg2 b27)
  have b184 : v 184 := u4x1 (d17625 v h) (neg2 b25) b18 b36
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u21x1 (d15086 v h) b9 b4 (neg2 b380) (neg2 b16) b81 b149 b328 b280 (neg2 b102) b248 b612 b508 (neg2 b21) b10 b544 b59 (neg2 b62) b507 b18 (neg2 b69)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d17630 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b379 : v 379 := u4x0 (d17629 v h) b18 (neg2 b21) b36
  have b323 : v 323 := u5x1 (d17627 v h) (neg2 b379) b18 (neg2 b21) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b328 : v 328 := u7x4 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b324 b325
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b239 : ¬ v 239 := u2x0 h.g13.c1138 (neg2 b104)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b25 : ¬ v 25 := u4x0 (d17625 v h) b184 b18 b36
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b101 : ¬ v 101 := u3x1 h.g19.c1702 (neg2 b328) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b238 : v 238 := u6x3 (d9876 v h) b80 (neg2 b77) b52 b237 b239
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b55 : v 55 := u2x1 h.g13.c1136 (neg2 b238)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b49 : ¬ v 49 := u4x2 h.g6.c538 (neg2 b33) (neg2 b39) (neg2 b55)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b10 : ¬ v 10 := u4x1 h.g2.c187 (neg2 b8) (neg2 b20) (neg2 b21)
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d17631 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 379 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b10 : v 10 := u3x2 h.g24.c2169 (neg2 b411) (neg2 b379)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d17632 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 379 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b18 : v 18 := u3x0 (d17630 v h) (neg2 b21) b36
  have b138 : ¬ v 138 := u4x0 (d17631 v h) (neg2 b379) (neg2 b21) b36
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b24 : ¬ v 24 := u8x2 (d14326 v h) (neg2 b2) b81 (neg2 b21) (neg2 b57) b248 (neg2 b18) b247
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b42 : ¬ v 42 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b45)
  have b89 : v 89 := u7x2 (d11176 v h) b24 (neg2 b578) (neg2 b102) (neg2 b93) (neg2 b444) b319
  exact u3x3 h.g8.c765 (neg2 b137) (neg2 b89) b42

theorem d17633 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b18 : v 18 := u3x0 (d17630 v h) (neg2 b21) b36
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b138 : ¬ v 138 := u4x0 (d17631 v h) (neg2 b379) (neg2 b21) b36
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b24 : ¬ v 24 := u8x2 (d14326 v h) (neg2 b2) b81 (neg2 b21) (neg2 b57) b248 (neg2 b18) b247
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b323 : v 323 := u4x0 (d17632 v h) (neg2 b379) (neg2 b21) b36
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b328 : v 328 := u7x4 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b324 b325
  have b317 : ¬ v 317 := u6x1 (d10205 v h) b24 b576 b578 b575 (neg2 b93)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b619 : v 619 := u4x3 (d10287 v h) b317 (neg2 b104) b620
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b50 : v 50 := u3x2 h.g39.c3512 (neg2 b619) (neg2 b376)
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b50) (neg2 b53)

theorem d17634 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b78 : ¬ v 78 := u2x1 h.g27.c2403 b378
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b18 : v 18 := u3x0 (d17630 v h) (neg2 b21) b36
  have b379 : ¬ v 379 := u3x0 (d17633 v h) (neg2 b21) b36
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b26 : ¬ v 26 := u5x2 (d12489 v h) (neg2 b63) (neg2 b444) (neg2 b476) (neg2 b18)
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b24 : ¬ v 24 := u8x2 (d14326 v h) (neg2 b2) b81 (neg2 b21) (neg2 b57) b248 (neg2 b18) b247
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b25 : v 25 := u8x5 (d14973 v h) b98 b58 (neg2 b29) b118 (neg2 b21) (neg2 b62) (neg2 b69)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b25) (neg2 b29)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d17635 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 45 ∨ ¬ v 9 ∨ ¬ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b43 : ¬ v 43 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b45)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  exact u4x4 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45) (neg2 b47)

theorem d17636 (v : Nat → Prop) (h : Inputs v) : v 578 ∨ ¬ v 9 ∨ v 18 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : ¬ v 578 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b25 : ¬ v 25 := u4x0 (d17625 v h) b184 b18 b36
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b316 : v 316 := u6x2 (d10051 v h) b14 (neg2 b85) b312 b313 (neg2 b311)
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b334 : ¬ v 334 := u3x0 h.g19.c1749 (neg2 b103) b42
  have b10 : ¬ v 10 := u5x0 (d17635 v h) (neg2 b45) (neg2 b9) (neg2 b6) b36
  have b507 : v 507 := u8x5 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b18 (neg2 b69)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  exact u7x7 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b333 b330

theorem d17637 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 53 ∨ ¬ v 9 ∨ ¬ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b51 : ¬ v 51 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b53)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  exact u4x4 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53) (neg2 b55)

theorem d17638 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 18 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b25 : ¬ v 25 := u4x0 (d17625 v h) b184 b18 b36
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b578 : v 578 := u4x0 (d17636 v h) (neg2 b9) b18 b36
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b329 : ¬ v 329 := u3x1 h.g35.c3075 (neg2 b578) b18
  have b364 : v 364 := u6x2 (d10107 v h) b14 (neg2 b85) (neg2 b359) b361 b360
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b286 : ¬ v 286 := u3x0 h.g15.c1377 (neg2 b104) b50
  have b10 : ¬ v 10 := u5x0 (d17637 v h) (neg2 b53) (neg2 b9) (neg2 b6) b36
  have b507 : v 507 := u8x5 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b18 (neg2 b69)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  exact u7x7 (d10015 v h) b4 (neg2 b85) (neg2 b281) b286 b283 b282 b285

theorem d17639 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 18 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b9 : ¬ v 9 := u3x0 (d17638 v h) b18 b36
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b25 : ¬ v 25 := u4x0 (d17625 v h) b184 b18 b36
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d17640 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b25 : ¬ v 25 := u4x0 (d17625 v h) b184 b18 b36
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b228 : v 228 := u6x5 (d9868 v h) b80 (neg2 b75) b36 b229 b227
  have b39 : v 39 := u2x1 h.g12.c1108 (neg2 b228)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b9 : ¬ v 9 := u3x0 (d17638 v h) b18 b36
  have b10 : ¬ v 10 := u3x0 (d17639 v h) b18 b36
  have b507 : v 507 := u8x5 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b18 (neg2 b69)
  have b5 : ¬ v 5 := u8x6 (d13532 v h) b95 b10 b9 b378 b252 (neg2 b6) b247
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d17641 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 578 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b18 : v 18 := u2x0 (d17640 v h) b36
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b382 : ¬ v 382 := u5x1 (d9726 v h) b59 b409 b410 b15
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b26 : ¬ v 26 := u4x2 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b32)
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b45 : ¬ v 45 := u5x1 (d17635 v h) (neg2 b10) (neg2 b9) (neg2 b6) b36
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b316 : v 316 := u6x2 (d10051 v h) b14 (neg2 b85) b312 b313 (neg2 b311)
  exact u2x2 h.g18.c1598 (neg2 b316) b103

theorem d17642 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 33 ∨ ¬ v 311 ∨ ¬ v 10 ∨ ¬ v 9 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b316 : v 316 := u6x2 (d10050 v h) b13 (neg2 b84) b312 b313 (neg2 b311)
  exact u3x3 h.g18.c1603 (neg2 b316) (neg2 b102) b39

theorem d17643 (v : Nat → Prop) (h : Inputs v) : v 578 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : ¬ v 578 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b18 : v 18 := u2x0 (d17640 v h) b36
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b33 : v 33 := u6x0 (d17641 v h) b578 (neg2 b2) (neg2 b10) (neg2 b9) b36
  have b6 : v 6 := u6x0 (d17642 v h) (neg2 b33) (neg2 b311) (neg2 b10) (neg2 b9) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b45 : ¬ v 45 := u5x1 (d17635 v h) (neg2 b10) (neg2 b9) (neg2 b6) b36
  have b53 : ¬ v 53 := u5x1 (d17637 v h) (neg2 b10) (neg2 b9) (neg2 b6) b36
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b89 : v 89 := u5x0 (d10049 v h) b316 b312 b313 (neg2 b311)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b347 : ¬ v 347 := u7x3 (d10093 v h) (neg2 b89) b45 b352 b349 b351 b348
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  exact u8x8 (d17621 v h) b347 b517 b533 (neg2 b381) (neg2 b13) b63 (neg2 b2) (neg2 b376)

theorem d17644 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b578 : v 578 := u5x0 (d17643 v h) (neg2 b2) (neg2 b10) (neg2 b9) b36
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b438 : ¬ v 438 := u2x0 h.g25.c2261 (neg2 b359)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b18 : v 18 := u2x0 (d17640 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b275 : ¬ v 275 := u2x1 h.g29.c2581 (neg2 b513)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b213 : v 213 := u8x1 (d14226 v h) (neg2 b2) (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b382 : ¬ v 382 := u5x1 (d9726 v h) b59 b409 b410 b15
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b26 : ¬ v 26 := u4x2 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b32)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b437 : v 437 := u5x4 (d9920 v h) b60 (neg2 b381) b438 b14
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b281 : v 281 := u2x1 h.g25.c2257 (neg2 b437)
  have b544 : ¬ v 544 := u3x0 h.g31.c2726 (neg2 b66) b16
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d17645 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b33 : v 33 := u5x0 (d17644 v h) (neg2 b2) (neg2 b10) (neg2 b9) b36
  have b578 : v 578 := u5x0 (d17643 v h) (neg2 b2) (neg2 b10) (neg2 b9) b36
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b364 : v 364 := u6x2 (d10106 v h) b13 (neg2 b84) (neg2 b359) b361 b360
  exact u3x3 h.g22.c1975 (neg2 b364) (neg2 b102) b39

theorem d17646 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b18 : v 18 := u2x0 (d17640 v h) b36
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b578 : v 578 := u5x0 (d17643 v h) (neg2 b2) (neg2 b10) (neg2 b9) b36
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b6 : v 6 := u5x0 (d17645 v h) (neg2 b2) (neg2 b10) (neg2 b9) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b53 : ¬ v 53 := u5x1 (d17637 v h) (neg2 b10) (neg2 b9) (neg2 b6) b36
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b85 : ¬ v 85 := u6x1 (d10107 v h) b14 b364 (neg2 b359) b361 b360
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  exact u4x4 (d13658 v h) (neg2 b444) (neg2 b138) b411 b60

theorem d17647 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 9 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b2 : ¬ v 2 := u4x0 (d17646 v h) (neg2 b10) (neg2 b9) b36
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b45 : ¬ v 45 := u5x1 (d17635 v h) (neg2 b10) (neg2 b9) (neg2 b6) b36
  have b53 : ¬ v 53 := u5x1 (d17637 v h) (neg2 b10) (neg2 b9) (neg2 b6) b36
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10307 v h) (neg2 b376) b2 b374 b375 b373

theorem d17648 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 10 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b18 : v 18 := u2x0 (d17640 v h) b36
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b4 : v 4 := u12x4 (d15041 v h) b10 (neg2 b379) b253 b508 b81 b21 (neg2 b20) (neg2 b62) b33 (neg2 b85) (neg2 b69)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b37 : v 37 := u11x0 (d14503 v h) b303 b351 (neg2 b102) b508 b301 b349 b10 (neg2 b61) b507 (neg2 b85)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u9x9 (d12458 v h) b24 (neg2 b38) b81 b58 (neg2 b37) b17 b257 (neg2 b93) (neg2 b73)

theorem d17649 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 10 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b33 : v 33 := u3x0 (d17648 v h) b10 b36
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b25 : ¬ v 25 := u9x3 (d13052 v h) (neg2 b33) (neg2 b14) b79 (neg2 b27) (neg2 b3) b192 b194 (neg2 b75)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b227 : v 227 := u6x4 (d9868 v h) b80 (neg2 b75) b36 b229 b228
  exact u2x2 h.g12.c1103 (neg2 b227) b87

theorem d17650 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b10 : ¬ v 10 := u3x0 (d17647 v h) (neg2 b9) b36
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b33 : v 33 := u3x0 (d17648 v h) b10 b36
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b14 : ¬ v 14 := u3x0 (d17649 v h) b10 b36
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b37 : v 37 := u11x0 (d14503 v h) b303 b351 (neg2 b102) b508 b301 b349 b10 (neg2 b61) b507 (neg2 b85)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b13 : ¬ v 13 := u4x1 h.g1.c108 (neg2 b9) (neg2 b37) (neg2 b39)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b29 : v 29 := u10x1 (d13779 v h) b81 (neg2 b27) b263 b88 b10 (neg2 b74) (neg2 b72) b253 (neg2 b6)
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  exact u8x8 (d13623 v h) (neg2 b27) b95 b378 b252 (neg2 b29) (neg2 b5) (neg2 b6) b247

theorem d17651 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 10 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b9 : ¬ v 9 := u2x0 (d17650 v h) b36
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b18 : v 18 := u2x0 (d17640 v h) b36
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b40 : v 40 := u8x2 (d8995 v h) (neg2 b257) b612 b367 b319 b24 b21 (neg2 b61)
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b37 : v 37 := u10x0 (d11219 v h) (neg2 b88) b351 b303 b508 (neg2 b102) b301 b349 b507 (neg2 b61)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b3 : ¬ v 3 := u4x0 h.g2.c228 (neg2 b10) (neg2 b33) (neg2 b37)
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  exact u2x2 (d8448 v h) (neg2 b411) b3

theorem d17652 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b58 : ¬ v 58 := u2x1 h.g27.c2402 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b9 : ¬ v 9 := u2x0 (d17650 v h) b36
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b30 : ¬ v 30 := u5x2 (d8566 v h) (neg2 b138) (neg2 b93) (neg2 b94) (neg2 b22)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d17653 (v : Nat → Prop) (h : Inputs v) : v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected z
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b612 : ¬ v 612 := u3x0 h.g39.c3440 (neg2 b62) b36
  have b444 : v 444 := u2x0 (d17490 v h) b36
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d17516 v h) b36
  have b378 : ¬ v 378 := u2x0 (d17619 v h) b36
  have b69 : v 69 := u3x2 (d15835 v h) b378 b70
  have b82 : ¬ v 82 := u2x1 h.g27.c2407 b378
  have b81 : ¬ v 81 := u2x1 h.g27.c2406 b378
  have b83 : ¬ v 83 := u2x1 h.g27.c2408 b378
  have b173 : v 173 := u2x0 (d17489 v h) b378
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 (d10756 v h) b36 (neg2 b173)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b21 : ¬ v 21 := u2x0 (d17634 v h) b36
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : v 18 := u2x0 (d17640 v h) b36
  have b9 : ¬ v 9 := u2x0 (d17650 v h) b36
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b2 : v 2 := u2x0 (d17652 v h) b36
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b10 : ¬ v 10 := u3x1 (d17651 v h) (neg2 b2) b36
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b40 : v 40 := u8x2 (d8995 v h) (neg2 b257) b612 b367 b319 b24 b21 (neg2 b61)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  exact u3x3 h.g8.c764 (neg2 b137) (neg2 b88) b34

theorem d17654 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 93 ∨ ¬ v 20 ∨ ¬ v 14 ∨ v 243 ∨ v 17 ∨ v 79 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b214 : v 214 := u8x2 (d14926 v h) (neg2 b9) (neg2 b14) (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b445 : v 445 := u9x2 (d17422 v h) b17 b19 (neg2 b86) b443 b548 b7 (neg2 b378) b444
  have b305 : ¬ v 305 := u5x2 (d10042 v h) b96 b310 b307 b306
  have b550 : ¬ v 550 := u10x1 (d17481 v h) b17 (neg2 b21) b548 (neg2 b445) (neg2 b58) (neg2 b379) (neg2 b377) (neg2 b86) b59
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d17655 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 27 ∨ v 359 ∨ v 311 ∨ ¬ v 100 ∨ ¬ v 86 ∨ ¬ v 14 ∨ v 289 ∨ v 337 ∨ v 444 ∨ ¬ v 21 ∨ v 591 ∨ v 587 ∨ v 443 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d17656 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 20 ∨ ¬ v 14 ∨ v 243 ∨ v 17 ∨ v 79 ∨ ¬ v 78 ∨ v 6 ∨ v 81 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x3 (d10490 v h) b443 b444 (neg2 b476) (neg2 b172)
  have b12 : ¬ v 12 := u14x0 (d17654 v h) b93 (neg2 b20) (neg2 b14) b243 b17 b79 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b184 : v 184 := u6x2 (d9837 v h) (neg2 b78) (neg2 b72) b183 b182 b6
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b29 : ¬ v 29 := u15x0 (d17655 v h) (neg2 b27) b359 b311 (neg2 b100) (neg2 b86) (neg2 b14) b289 b337 b444 (neg2 b21) b591 b587 b443 (neg2 b10)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b580 : v 580 := u11x5 (d5087 v h) b23 b316 b364 b360 b312 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b65 : v 65 := u2x1 h.g35.c3097 (neg2 b580)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  exact u4x4 h.g2.c224 (neg2 b14) (neg2 b16) (neg2 b31) (neg2 b32)

theorem d17657 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 93 ∨ v 8 ∨ ¬ v 14 ∨ v 444 ∨ ¬ v 21 ∨ v 411 ∨ v 575 ∨ v 443 ∨ v 18 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b576 : v 576 := u10x7 (d13085 v h) b19 b443 b575 b411 b8 (neg2 b62) (neg2 b93) b444 b18
  exact u2x2 h.g35.c3056 (neg2 b576) b65

theorem d17658 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ v 578 ∨ ¬ v 93 ∨ v 8 ∨ ¬ v 20 ∨ v 17 ∨ v 444 ∨ ¬ v 21 ∨ v 411 ∨ v 575 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b19 : v 19 := u10x0 (d13085 v h) b443 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  exact u12x12 (d13155 v h) b275 (neg2 b377) b59 b373 (neg2 b378) b5 (neg2 b20) b17 b7 (neg2 b93) b576 b444

theorem d17659 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 327 ∨ v 279 ∨ v 7 ∨ v 213 ∨ ¬ v 14 ∨ v 280 ∨ v 328 ∨ v 243 ∨ v 325 ∨ v 277 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b31)
  have b29 : ¬ v 29 := u4x2 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b31)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b275 : ¬ v 275 := u7x6 (d10010 v h) (neg2 b87) b25 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10067 v h) (neg2 b87) b25 b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d17660 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ v 23 ∨ v 17 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b445 : ¬ v 445 := u4x1 (d11251 v h) b17 (neg2 b578) (neg2 b58)
  exact u5x5 (d10348 v h) b23 (neg2 b359) b445 b443 b444

theorem d17661 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 14 ∨ v 280 ∨ v 328 ∨ v 243 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ v 6 ∨ v 81 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b93 : v 93 := u16x0 (d17656 v h) (neg2 b20) (neg2 b14) b243 b17 b79 (neg2 b78) b6 b81 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b576 : v 576 := u15x0 (d17658 v h) b578 (neg2 b93) b8 (neg2 b20) b17 b444 (neg2 b21) b411 b575 (neg2 b377) b59 (neg2 b378) b18 (neg2 b9)
  have b31 : ¬ v 31 := u14x0 (d17659 v h) b327 b279 b7 b213 (neg2 b14) b280 b328 b243 b325 b277 (neg2 b3) (neg2 b58) (neg2 b10)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  exact u3x3 h.g28.c2432 (neg2 b476) (neg2 b65) b31

theorem d17662 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 20 ∨ v 23 ∨ ¬ v 14 ∨ v 243 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b100 : ¬ v 100 := u2x1 h.g12.c1096 (neg2 b224)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b182 : v 182 := u6x4 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b6
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b353 : ¬ v 353 := u5x3 (d10098 v h) b97 b354 b355 b358
  have b305 : ¬ v 305 := u5x2 (d10042 v h) b96 b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d17663 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 280 ∨ v 328 ∨ v 243 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ v 60 ∨ v 6 ∨ v 81 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b20 : ¬ v 20 := u18x0 (d17661 v h) (neg2 b14) b280 b328 b243 (neg2 b3) b79 (neg2 b78) b6 b81 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b93 : v 93 := u10x0 (d17662 v h) b20 b23 (neg2 b14) b243 (neg2 b78) b6 (neg2 b58) (neg2 b10) (neg2 b9)
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : ¬ v 329 := u5x0 (d10344 v h) b18 b445 b443 b444
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d17664 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 548 ∨ v 578 ∨ v 576 ∨ ¬ v 86 ∨ v 17 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u10x1 (d17481 v h) b17 (neg2 b21) b548 (neg2 b445) (neg2 b58) (neg2 b379) (neg2 b377) (neg2 b86) b59
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d17665 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 65 ∨ v 578 ∨ v 576 ∨ ¬ v 172 ∨ ¬ v 20 ∨ v 218 ∨ v 17 ∨ ¬ v 78 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b19 : v 19 := u11x0 (d17664 v h) b548 b578 b576 (neg2 b86) b17 b444 (neg2 b21) (neg2 b58) b443 b59
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b219 : v 219 := u6x3 (d9861 v h) (neg2 b78) (neg2 b72) b218 b8 b217
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17666 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 578 ∨ v 576 ∨ v 93 ∨ ¬ v 20 ∨ v 218 ∨ v 243 ∨ v 17 ∨ ¬ v 78 ∨ v 81 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b207 : ¬ v 207 := u5x3 (d10490 v h) b443 b444 (neg2 b476) (neg2 b172)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b29 : ¬ v 29 := u16x0 (d17665 v h) (neg2 b65) b578 b576 (neg2 b172) (neg2 b20) b218 b17 (neg2 b78) b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b5 : ¬ v 5 := u4x0 h.g0.c73 (neg2 b13) (neg2 b27) (neg2 b31)
  have b15 : ¬ v 15 := u4x1 h.g1.c84 (neg2 b13) (neg2 b31) (neg2 b32)
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  exact u2x2 h.g10.c931 (neg2 b179) b15

theorem d17667 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 578 ∨ v 576 ∨ v 93 ∨ v 183 ∨ v 17 ∨ ¬ v 78 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b548 : v 548 := u11x1 (d17664 v h) b19 b578 b576 (neg2 b86) b17 b444 (neg2 b21) (neg2 b58) b443 b59
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b184 : v 184 := u6x2 (d9837 v h) (neg2 b78) (neg2 b72) b183 b182 b6
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17668 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 578 ∨ v 576 ∨ v 93 ∨ ¬ v 20 ∨ v 14 ∨ v 17 ∨ v 79 ∨ ¬ v 78 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b27 : ¬ v 27 := u16x0 (d17667 v h) (neg2 b29) b578 b576 b93 b183 b17 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x3 (d9861 v h) (neg2 b78) (neg2 b72) b218 b8 b217
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b19 : v 19 := u12x10 (d6284 v h) (neg2 b94) b292 b340 b444 b336 b288 b289 b337 (neg2 b86) b443 b27
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  exact u4x4 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b19) (neg2 b21)

theorem d17669 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 13 ∨ ¬ v 32 ∨ v 177 ∨ ¬ v 27 ∨ v 178 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c73 (neg2 b13) (neg2 b27) (neg2 b31)
  have b15 : ¬ v 15 := u4x1 h.g1.c84 (neg2 b13) (neg2 b31) (neg2 b32)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  exact u2x2 h.g10.c931 (neg2 b179) b15

theorem d17670 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 32 ∨ ¬ v 87 ∨ ¬ v 94 ∨ ¬ v 78 ∨ v 18 ∨ v 4 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b32)
  exact u9x9 (d5824 v h) (neg2 b87) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26

theorem d17671 (v : Nat → Prop) (h : Inputs v) : v 578 ∨ v 576 ∨ v 93 ∨ ¬ v 20 ∨ v 14 ∨ v 243 ∨ v 17 ∨ v 79 ∨ ¬ v 78 ∨ v 60 ∨ v 6 ∨ v 81 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : ¬ v 578 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b207 : ¬ v 207 := u5x3 (d10490 v h) b443 b444 (neg2 b476) (neg2 b172)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b65 : ¬ v 65 := u17x0 (d17666 v h) b578 b576 b93 (neg2 b20) b218 b243 b17 (neg2 b78) b81 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b29 : ¬ v 29 := u17x0 (d17668 v h) b578 b576 b93 (neg2 b20) b14 b17 b79 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b179 : ¬ v 179 := u8x0 (d17670 v h) (neg2 b32) (neg2 b87) (neg2 b94) (neg2 b78) b18 b4 (neg2 b2)
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b281 : v 281 := u7x1 (d5349 v h) b60 (neg2 b78) b14 (neg2 b13) b6 (neg2 b5)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d17672 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ ¬ v 20 ∨ v 17 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b23 : v 23 := u6x1 (d17660 v h) (neg2 b578) b17 b444 (neg2 b58) b443
  have b13 : v 13 := u7x1 (d10984 v h) (neg2 b58) (neg2 b23) b7 (neg2 b20) b323 b59
  exact u4x4 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21) (neg2 b23)

theorem d17673 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 548 ∨ ¬ v 86 ∨ v 7 ∨ v 17 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b445 : v 445 := u9x2 (d17422 v h) b17 b19 (neg2 b86) b443 b548 b7 (neg2 b378) b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u10x1 (d17481 v h) b17 (neg2 b21) b548 (neg2 b445) (neg2 b58) (neg2 b379) (neg2 b377) (neg2 b86) b59
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d17674 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 65 ∨ ¬ v 172 ∨ ¬ v 20 ∨ v 218 ∨ v 17 ∨ ¬ v 78 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b548 : ¬ v 548 := u3x0 h.g32.c2766 (neg2 b65) b23
  have b19 : v 19 := u10x0 (d17673 v h) b548 (neg2 b86) b7 b17 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b219 : v 219 := u6x3 (d9861 v h) (neg2 b78) (neg2 b72) b218 b8 b217
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17675 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 20 ∨ v 14 ∨ v 243 ∨ v 17 ∨ v 79 ∨ ¬ v 78 ∨ v 60 ∨ v 6 ∨ v 81 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b207 : ¬ v 207 := u5x3 (d10490 v h) b443 b444 (neg2 b476) (neg2 b172)
  have b576 : v 576 := u21x1 (d17671 v h) b578 b93 (neg2 b20) b14 b243 b17 b79 (neg2 b78) b60 b6 b81 b444 (neg2 b21) (neg2 b58) b443 b59 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b29 : ¬ v 29 := u14x0 (d17674 v h) (neg2 b65) (neg2 b172) (neg2 b20) b218 b17 (neg2 b78) b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : ¬ v 13 := u7x1 (d17669 v h) (neg2 b31) (neg2 b32) b177 (neg2 b27) b178 b79
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d17677 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 576 ∨ ¬ v 93 ∨ v 183 ∨ ¬ v 102 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 21 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b66 : ¬ v 66 := u3x1 h.g35.c3064 (neg2 b576) b24
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b182 : v 182 := u6x4 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b6
  have b86 : v 86 := u2x1 h.g10.c937 (neg2 b182)
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d17678 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 214 ∨ ¬ v 31 ∨ v 327 ∨ v 279 ∨ v 7 ∨ v 280 ∨ v 328 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b323 : ¬ v 323 := u7x6 (d10067 v h) (neg2 b87) b25 b328 b325 b324 b327
  have b275 : ¬ v 275 := u7x6 (d10010 v h) (neg2 b87) b25 b280 b277 b276 b279
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d17679 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 93 ∨ v 280 ∨ v 328 ∨ v 325 ∨ v 277 ∨ v 17 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b275 : ¬ v 275 := u7x6 (d10009 v h) b17 (neg2 b86) b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d17680 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 280 ∨ v 328 ∨ v 243 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ v 60 ∨ v 6 ∨ v 81 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b14 : ¬ v 14 := u18x0 (d17663 v h) b280 b328 b243 (neg2 b3) b79 (neg2 b78) b60 b6 b81 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b93 : v 93 := u19x0 (d17675 v h) (neg2 b20) b14 b243 b17 b79 (neg2 b78) b60 b6 b81 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b576 : v 576 := u15x0 (d17658 v h) b578 (neg2 b93) b8 (neg2 b20) b17 b444 (neg2 b21) b411 b575 (neg2 b377) b59 (neg2 b378) b18 (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b15 : ¬ v 15 := u10x0 (d17677 v h) (neg2 b576) (neg2 b93) b183 (neg2 b102) (neg2 b78) b6 (neg2 b21) (neg2 b10) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b29 : ¬ v 29 := u12x0 (d17678 v h) b214 (neg2 b31) b327 b279 b7 b280 b328 (neg2 b3) (neg2 b58) (neg2 b10) (neg2 b9)
  have b86 : ¬ v 86 := u8x0 (d17679 v h) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  exact u4x4 (d16465 v h) b208 b207 b29 (neg2 b75)

theorem d17681 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 212 ∨ v 7 ∨ ¬ v 29 ∨ v 222 ∨ v 20 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c332 (neg2 b21) (neg2 b29) (neg2 b31)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  exact u4x4 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21) (neg2 b24)

theorem d17682 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 27 ∨ ¬ v 19 ∨ ¬ v 29 ∨ v 60 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ v 607 ∨ ¬ v 377 ∨ v 18 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : v 66 := u12x0 (d14729 v h) (neg2 b19) (neg2 b377) b27 b16 (neg2 b24) b444 b18 (neg2 b101) b607 b6 b60
  exact u3x3 h.g28.c2433 (neg2 b476) (neg2 b66) b32

theorem d17683 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 25 ∨ ¬ v 86 ∨ v 280 ∨ v 328 ∨ v 325 ∨ v 277 ∨ v 17 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b275 : ¬ v 275 := u7x6 (d10009 v h) b17 (neg2 b86) b280 b277 b276 b279
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d17684 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 93 ∨ v 20 ∨ v 183 ∨ v 280 ∨ v 328 ∨ v 17 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u9x0 (d17683 v h) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b182 : v 182 := u6x4 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b6
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d17685 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 25 ∨ v 263 ∨ v 29 ∨ v 183 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ v 81 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b184 : v 184 := u6x2 (d9837 v h) (neg2 b78) (neg2 b72) b183 b182 b6
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  exact u2x2 h.g11.c945 (neg2 b184) b16

theorem d17686 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 20 ∨ v 218 ∨ v 183 ∨ v 280 ∨ v 328 ∨ v 243 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ v 6 ∨ v 81 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b29 : ¬ v 29 := u14x0 (d17684 v h) b93 b20 b183 b280 b328 b17 (neg2 b3) b79 (neg2 b78) b6 (neg2 b58) (neg2 b10) (neg2 b9)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b25 : v 25 := u9x1 (d17683 v h) (neg2 b94) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : ¬ v 212 := u11x0 (d17685 v h) (neg2 b25) b263 b29 b183 (neg2 b3) (neg2 b78) b6 b81 (neg2 b10) (neg2 b9)
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b217 : v 217 := u6x5 (d9861 v h) (neg2 b78) (neg2 b72) b218 b219 b8
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b26 : v 26 := u9x8 (d5824 v h) (neg2 b87) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  exact u8x8 (d17670 v h) (neg2 b179) (neg2 b32) (neg2 b87) (neg2 b94) (neg2 b78) b18 b4 (neg2 b2)

theorem d17687 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ v 60 ∨ v 6 ∨ v 81 ∨ v 33 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b14 : ¬ v 14 := u18x0 (d17663 v h) b280 b328 b243 (neg2 b3) b79 (neg2 b78) b60 b6 b81 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b20 : ¬ v 20 := u19x0 (d17680 v h) b280 b328 b243 (neg2 b3) b79 (neg2 b78) b60 b6 b81 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d12793 v h) b20 (neg2 b75)
  have b93 : v 93 := u18x0 (d17686 v h) b20 b218 b183 b280 b328 b243 (neg2 b3) b79 (neg2 b78) b6 b81 (neg2 b21) (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b86 : ¬ v 86 := u8x0 (d17679 v h) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  exact u6x6 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b182 b6

theorem d17688 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 25 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 325 ∨ v 277 ∨ v 17 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u9x9 (d17683 v h) (neg2 b94) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17689 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 214 ∨ ¬ v 29 ∨ v 93 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 78 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  exact u16x16 (d17667 v h) (neg2 b27) (neg2 b29) b578 b576 b93 b183 b17 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)

theorem d17690 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 20 ∨ ¬ v 243 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u5x3 (d10490 v h) b443 b444 (neg2 b476) (neg2 b172)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b101 : ¬ v 101 := u8x0 (d17688 v h) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b14 : ¬ v 14 := u15x0 (d17689 v h) b214 (neg2 b29) b93 (neg2 b20) b17 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b576 : v 576 := u17x2 (d17668 v h) (neg2 b29) b578 b93 (neg2 b20) b14 b17 b79 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u14x1 (d17674 v h) (neg2 b29) (neg2 b172) (neg2 b20) b218 b17 (neg2 b78) b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  exact u2x2 h.g35.c3056 (neg2 b576) b65

theorem d17691 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b172 : ¬ v 172 := u5x4 (d10490 v h) b443 b444 (neg2 b476) (neg2 b207)
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d17692 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 243 ∨ ¬ v 3 ∨ v 79 ∨ ¬ v 78 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b93 : v 93 := u14x0 (d17690 v h) (neg2 b20) (neg2 b243) (neg2 b3) b79 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b576 : v 576 := u15x0 (d17658 v h) b578 (neg2 b93) b8 (neg2 b20) b17 b444 (neg2 b21) b411 b575 (neg2 b377) b59 (neg2 b378) b18 (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b218 : v 218 := u14x4 (d17674 v h) (neg2 b29) (neg2 b65) (neg2 b172) (neg2 b20) b17 (neg2 b78) b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d17693 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 580 ∨ v 548 ∨ ¬ v 86 ∨ v 25 ∨ ¬ v 29 ∨ ¬ v 94 ∨ v 17 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b445 : ¬ v 445 := u10x4 (d17474 v h) b17 b398 (neg2 b21) b548 (neg2 b58) (neg2 b379) (neg2 b377) (neg2 b86) b59
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b19 : v 19 := u8x1 (d17448 v h) b17 (neg2 b58) b443 (neg2 b86) b548 b445 b444
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  exact u3x3 h.g35.c3117 (neg2 b582) (neg2 b335) b27

theorem d17694 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 6 ∨ v 33 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b243 : v 243 := u17x0 (d17687 v h) (neg2 b3) b79 (neg2 b78) b60 b6 b81 b33 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b101 : ¬ v 101 := u8x0 (d17688 v h) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b20 : ¬ v 20 := u14x0 (d17692 v h) (neg2 b243) (neg2 b3) b79 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b323 : v 323 := u13x0 (d17693 v h) b580 b548 (neg2 b86) b25 (neg2 b29) (neg2 b94) b17 b444 (neg2 b21) (neg2 b58) b443 b59
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b27 : ¬ v 27 := u16x0 (d17667 v h) (neg2 b29) b578 b576 b93 b183 b17 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)
  exact u6x6 (d10212 v h) b27 (neg2 b287) b582 b579 (neg2 b94) b580

theorem d17695 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 33 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b137 : v 137 := u12x0 (d17694 v h) b6 b33 b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b544 : v 544 := u8x4 (d14960 v h) b6 (neg2 b377) b4 b444 (neg2 b85) b18 b60
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b149 : v 149 := u7x1 (d14994 v h) (neg2 b544) (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b22 : ¬ v 22 := u4x1 h.g4.c331 (neg2 b21) (neg2 b29) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b600 : ¬ v 600 := u3x0 h.g37.c3319 (neg2 b64) b12
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b576 : ¬ v 576 := u3x0 h.g35.c3063 (neg2 b64) b22
  have b329 : ¬ v 329 := u9x0 (d14654 v h) b600 (neg2 b99) b4 b599 b443 b18 b444 b6
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b19 : ¬ v 19 := u8x5 (d14569 v h) b329 (neg2 b382) (neg2 b377) b16 (neg2 b24) b6 b60
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  exact u2x2 h.g25.c2246 (neg2 b433) b281

theorem d17696 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 25 ∨ v 27 ∨ v 8 ∨ v 7 ∨ v 280 ∨ v 328 ∨ v 325 ∨ v 277 ∨ v 17 ∨ ¬ v 78 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b94 : ¬ v 94 := u9x0 (d17683 v h) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b219 : v 219 := u6x3 (d9861 v h) (neg2 b78) (neg2 b72) b218 b8 b217
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17697 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 8 ∨ v 7 ∨ v 280 ∨ v 328 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 19 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b172 : ¬ v 172 := u14x0 (d17696 v h) b25 b27 b8 b7 b280 b328 b325 b277 b17 (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b219 : v 219 := u6x3 (d9861 v h) (neg2 b78) (neg2 b72) b218 b8 b217
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17698 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 280 ∨ v 328 ∨ v 243 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b29 : ¬ v 29 := u15x0 (d17697 v h) b8 b7 b280 b328 b17 (neg2 b3) (neg2 b78) b19 (neg2 b6) b444 (neg2 b58) b443 (neg2 b10) (neg2 b9)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b25 : v 25 := u9x1 (d17683 v h) (neg2 b94) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b218 : v 218 := u6x2 (d9861 v h) (neg2 b78) (neg2 b72) b219 b8 b217
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d17699 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 20 ∨ v 17 ∨ v 19 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b578 : v 578 := u11x2 (d17664 v h) b19 b548 b576 (neg2 b86) b17 b444 (neg2 b21) (neg2 b58) b443 b59
  exact u4x4 (d11251 v h) b17 (neg2 b445) (neg2 b578) (neg2 b58)

theorem d17700 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 17 ∨ ¬ v 78 ∨ v 19 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b86 : ¬ v 86 := u9x0 (d17699 v h) b20 b17 b19 b444 (neg2 b21) (neg2 b58) b443 b59
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u3x3 (d8262 v h) (neg2 b78) b414 b413

theorem d17701 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 6 ∨ v 33 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  exact u13x13 (d17698 v h) (neg2 b20) b280 b328 b243 (neg2 b3) (neg2 b78) (neg2 b6) b444 (neg2 b21) (neg2 b58) b443 (neg2 b10) (neg2 b9)

theorem d17702 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 6 ∨ v 33 ∨ v 444 ∨ ¬ v 21 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b20 : v 20 := u10x0 (d17700 v h) b17 (neg2 b78) b19 b444 (neg2 b21) (neg2 b58) b443 b59 b18
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b243 : v 243 := u12x0 (d17701 v h) (neg2 b20) (neg2 b3) (neg2 b78) (neg2 b6) b33 b444 (neg2 b21) (neg2 b58) b443 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b101 : ¬ v 101 := u8x0 (d17688 v h) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d17703 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 218 ∨ v 243 ∨ ¬ v 173 ∨ v 217 ∨ v 81 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b8 : ¬ v 8 := u6x1 (d11097 v h) (neg2 b100) (neg2 b10) b243 (neg2 b173) b81
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d17704 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b6 : v 6 := u11x0 (d17695 v h) b33 b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b78 : ¬ v 78 := u11x0 (d17702 v h) (neg2 b6) b33 b444 (neg2 b21) b443 (neg2 b68) b59 b18 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b179 : ¬ v 179 := u8x0 (d17703 v h) b218 b243 (neg2 b173) b217 b81 (neg2 b10) (neg2 b9)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d17705 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 328 ∨ v 93 ∨ v 25 ∨ ¬ v 29 ∨ ¬ v 172 ∨ ¬ v 20 ∨ v 325 ∨ v 277 ∨ v 8 ∨ v 17 ∨ ¬ v 78 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b65 : ¬ v 65 := u14x1 (d17674 v h) (neg2 b29) (neg2 b172) (neg2 b20) b218 b17 (neg2 b78) b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b27 : v 27 := u14x2 (d17696 v h) (neg2 b172) b25 b8 b7 b280 b328 b325 b277 b17 (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  exact u16x16 (d17667 v h) (neg2 b27) (neg2 b29) b578 b576 b93 b183 b17 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b10) (neg2 b9)

theorem d17706 (v : Nat → Prop) (h : Inputs v) : v 328 ∨ v 93 ∨ v 25 ∨ ¬ v 29 ∨ ¬ v 172 ∨ ¬ v 20 ∨ v 325 ∨ v 277 ∨ v 8 ∨ v 17 ∨ ¬ v 78 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b328 : ¬ v 328 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b94 : v 94 := u20x0 (d17705 v h) b328 b93 b25 (neg2 b29) (neg2 b172) (neg2 b20) b325 b277 b8 b17 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b280 : v 280 := u9x3 (d17683 v h) (neg2 b94) b25 (neg2 b86) b328 b325 b277 b17 (neg2 b58)
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  exact u2x2 h.g23.c2100 (neg2 b393) b44

theorem d17707 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 20 ∨ v 8 ∨ v 243 ∨ ¬ v 21 ∨ v 619 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b281 : ¬ v 281 := u5x0 (d10291 v h) b50 (neg2 b104) b620 b619
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  exact u2x2 h.g25.c2224 (neg2 b425) b281

theorem d17708 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 172 ∨ v 328 ∨ ¬ v 20 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b93 : v 93 := u20x1 (d17706 v h) b328 b25 (neg2 b29) (neg2 b172) (neg2 b20) b325 b277 b8 b17 (neg2 b78) b243 b6 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b576 : v 576 := u15x0 (d17658 v h) b578 (neg2 b93) b8 (neg2 b20) b17 b444 (neg2 b21) b411 b575 (neg2 b377) b59 (neg2 b378) b18 (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b218 : v 218 := u14x4 (d17674 v h) (neg2 b29) (neg2 b65) (neg2 b172) (neg2 b20) b17 (neg2 b78) b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d17709 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b33 : v 33 := u10x0 (d17704 v h) b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b29 : ¬ v 29 := u17x0 (d17708 v h) (neg2 b172) b328 (neg2 b20) b8 (neg2 b3) (neg2 b78) b243 b6 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b425 : v 425 := u11x7 (d15813 v h) (neg2 b58) b508 (neg2 b36) b8 (neg2 b3) (neg2 b20) b444 b60 (neg2 b33) b18
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b81 : v 81 := u19x9 (d17680 v h) (neg2 b20) b280 b328 b243 (neg2 b3) b79 (neg2 b78) b60 b6 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b25 : v 25 := u9x1 (d17683 v h) (neg2 b94) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b285 : v 285 := u7x6 (d10018 v h) (neg2 b86) b18 (neg2 b281) b286 b283 b282
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b26 : v 26 := u3x2 h.g15.c1368 (neg2 b285) (neg2 b94)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d17710 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 78 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b33 : v 33 := u10x0 (d17704 v h) b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b172 : ¬ v 172 := u14x0 (d17709 v h) (neg2 b20) (neg2 b78) b243 b6 b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b576 : v 576 := u15x0 (d17658 v h) b578 (neg2 b93) b8 (neg2 b20) b17 b444 (neg2 b21) b411 b575 (neg2 b377) b59 (neg2 b378) b18 (neg2 b9)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b214 : v 214 := u12x1 (d17678 v h) (neg2 b29) (neg2 b31) b327 b279 b7 b280 b328 (neg2 b3) (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  exact u10x10 (d17677 v h) (neg2 b15) (neg2 b576) (neg2 b93) b183 (neg2 b102) (neg2 b78) b6 (neg2 b21) (neg2 b10) (neg2 b9)

theorem d17711 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 172 ∨ ¬ v 19 ∨ v 20 ∨ v 325 ∨ v 277 ∨ v 8 ∨ ¬ v 3 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b224 : ¬ v 224 := u12x0 (d17682 v h) b27 (neg2 b19) (neg2 b29) b60 b6 b444 (neg2 b21) b607 (neg2 b377) b18 (neg2 b10)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b101 : ¬ v 101 := u8x0 (d17688 v h) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d17712 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 19 ∨ v 20 ∨ v 8 ∨ ¬ v 78 ∨ v 243 ∨ v 6 ∨ v 207 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : ¬ v 85 := u3x1 h.g10.c900 (neg2 b172) b6
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b29 : ¬ v 29 := u14x0 (d17711 v h) (neg2 b172) (neg2 b19) b20 b325 b277 b8 (neg2 b3) b6 b444 (neg2 b21) (neg2 b58) b18 (neg2 b10)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b7 : v 7 := u6x5 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b213
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b81 : ¬ v 81 := u6x0 (d9821 v h) (neg2 b75) b158 b159 b157 b34
  exact u18x18 (d17686 v h) b93 b20 b218 b183 b280 b328 b243 (neg2 b3) b79 (neg2 b78) b6 b81 (neg2 b21) (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)

theorem d17713 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b33 : v 33 := u10x0 (d17704 v h) b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b20 : ¬ v 20 := u13x0 (d17710 v h) (neg2 b78) b243 b6 b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b19 : v 19 := u10x3 (d17700 v h) b20 b17 (neg2 b78) b444 (neg2 b21) (neg2 b58) b443 b59 b18
  have b172 : ¬ v 172 := u15x0 (d17712 v h) (neg2 b19) b20 b8 (neg2 b78) b243 b6 b207 b444 (neg2 b21) (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b224 : ¬ v 224 := u12x0 (d17682 v h) b27 (neg2 b19) (neg2 b29) b60 b6 b444 (neg2 b21) b607 (neg2 b377) b18 (neg2 b10)
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b281 : ¬ v 281 := u7x2 (d10016 v h) (neg2 b87) b26 b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10072 v h) (neg2 b87) b26 b334 b331 b333 b330
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d17714 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 6 ∨ v 444 ∨ ¬ v 21 ∨ v 599 ∨ ¬ v 382 ∨ v 411 ∨ v 575 ∨ ¬ v 377 ∨ v 443 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b99 : v 99 := u10x0 (d13384 v h) b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b8 : v 8 := u5x1 (d10320 v h) (neg2 b99) b208 b207 b206
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b149 : v 149 := u7x1 (d14994 v h) (neg2 b544) (neg2 b29) (neg2 b21) (neg2 b476) b18 b148
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b600 : ¬ v 600 := u3x0 h.g37.c3319 (neg2 b64) b12
  have b24 : v 24 := u2x1 h.g9.c807 (neg2 b149)
  have b329 : ¬ v 329 := u9x0 (d14654 v h) b600 (neg2 b99) b4 b599 b443 b18 b444 b6
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b19 : ¬ v 19 := u8x5 (d14569 v h) b329 (neg2 b382) (neg2 b377) b16 (neg2 b24) b6 b60
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  exact u2x2 h.g25.c2268 (neg2 b441) b281

theorem d17715 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b33 : v 33 := u10x0 (d17704 v h) b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b78 : v 78 := u14x0 (d17714 v h) b6 b444 (neg2 b21) b599 (neg2 b382) b411 b575 (neg2 b377) b443 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b243 : v 243 := u12x1 (d17713 v h) (neg2 b78) b6 b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b20 : ¬ v 20 := u14x0 (d17692 v h) (neg2 b243) (neg2 b3) b79 (neg2 b78) b6 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b19 : v 19 := u10x3 (d17700 v h) b20 b17 (neg2 b78) b444 (neg2 b21) (neg2 b58) b443 b59 b18
  exact u14x14 (d17711 v h) (neg2 b29) (neg2 b172) (neg2 b19) b20 b325 b277 b8 (neg2 b3) b6 b444 (neg2 b21) (neg2 b58) b18 (neg2 b10)

theorem d17716 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 20 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b280 : v 280 := u13x1 (d17698 v h) (neg2 b20) b328 b243 (neg2 b3) (neg2 b78) (neg2 b6) b444 (neg2 b21) (neg2 b58) b443 (neg2 b10) (neg2 b9)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b329 : ¬ v 329 := u5x1 (d10285 v h) b42 (neg2 b103) b615 b616
  have b426 : v 426 := u5x3 (d9909 v h) (neg2 b62) (neg2 b378) b8 b425
  exact u2x2 h.g25.c2227 (neg2 b426) b329

theorem d17717 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b6 : v 6 := u10x0 (d17715 v h) b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b33 : v 33 := u10x0 (d17704 v h) b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b20 : v 20 := u10x0 (d17700 v h) b17 (neg2 b78) b19 b444 (neg2 b21) (neg2 b58) b443 b59 b18
  have b243 : v 243 := u13x0 (d17716 v h) (neg2 b20) b8 (neg2 b3) (neg2 b78) (neg2 b6) b444 (neg2 b21) (neg2 b58) (neg2 b378) (neg2 b2) (neg2 b10) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b101 : ¬ v 101 := u11x1 (d13563 v h) b27 (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d17718 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 218 ∨ v 213 ∨ v 212 ∨ v 217 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17719 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b6 : v 6 := u10x0 (d17715 v h) b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b78 : ¬ v 78 := u10x0 (d17717 v h) b444 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b20 : ¬ v 20 := u9x0 (d17718 v h) b218 b213 b212 b217 (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b281 : ¬ v 281 := u8x0 (d13446 v h) b576 b444 b18 b443 b575 b19 (neg2 b93)
  have b329 : ¬ v 329 := u8x0 (d11247 v h) b19 b443 b575 (neg2 b93) b576 b444 b18
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d17720 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 94 ∨ v 8 ∨ v 7 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d17722 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 29 ∨ ¬ v 444 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  exact u4x4 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29) (neg2 b31)

theorem d17723 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 87 ∨ ¬ v 101 ∨ ¬ v 86 ∨ v 280 ∨ v 592 ∨ v 588 ∨ ¬ v 29 ∨ v 104 ∨ ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b359 : ¬ v 359 := u6x3 (d10108 v h) (neg2 b87) b31 b364 b361 b360
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b275 : ¬ v 275 := u7x6 (d10009 v h) b17 (neg2 b86) b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d17724 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 100 ∨ v 319 ∨ v 367 ∨ v 32 ∨ v 313 ∨ v 361 ∨ ¬ v 87 ∨ ¬ v 101 ∨ ¬ v 86 ∨ v 592 ∨ v 588 ∨ v 608 ∨ v 364 ∨ ¬ v 61 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b321 : ¬ v 321 := u2x0 h.g18.c1636 b96
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b369 : v 369 := u10x7 (d11231 v h) b32 b367 b319 b608 (neg2 b87) (neg2 b101) b321 b607 (neg2 b61)
  exact u2x2 h.g22.c2008 (neg2 b369) b97

theorem d17725 (v : Nat → Prop) (h : Inputs v) : v 217 ∨ v 313 ∨ v 361 ∨ ¬ v 87 ∨ ¬ v 101 ∨ v 218 ∨ v 213 ∨ v 183 ∨ ¬ v 86 ∨ v 592 ∨ v 588 ∨ ¬ v 29 ∨ v 364 ∨ v 17 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 20 ∨ ¬ v 61 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : ¬ v 217 := fun z => rejected (Or.inl z)
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b219 : v 219 := u6x3 (d9861 v h) (neg2 b78) (neg2 b72) b218 b8 b217
  have b212 : v 212 := u9x3 (d17718 v h) (neg2 b20) b218 b213 b217 (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b184 : v 184 := u6x2 (d9837 v h) (neg2 b78) (neg2 b72) b183 b182 b6
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b23 : v 23 := u16x0 (d17724 v h) (neg2 b100) b319 b367 b32 b313 b361 (neg2 b87) (neg2 b101) (neg2 b86) b592 b588 b608 b364 (neg2 b61) (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  exact u9x9 (d15847 v h) b19 (neg2 b100) (neg2 b86) b22 (neg2 b61) b550 b606 b603 b547

theorem d17726 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 86 ∨ v 280 ∨ v 592 ∨ v 588 ∨ ¬ v 29 ∨ v 104 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 20 ∨ ¬ v 61 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b94 : ¬ v 94 := u9x0 (d17683 v h) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b101 : v 101 := u7x0 (d17720 v h) b94 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b93 : ¬ v 93 := u8x1 (d17679 v h) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b14 : ¬ v 14 := u14x0 (d17723 v h) (neg2 b87) (neg2 b101) (neg2 b86) b280 b592 b588 (neg2 b29) b104 (neg2 b3) (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b217 : v 217 := u23x0 (d17725 v h) b313 b361 (neg2 b87) (neg2 b101) b218 b213 b183 (neg2 b86) b592 b588 (neg2 b29) b364 b17 (neg2 b78) b6 (neg2 b20) (neg2 b61) (neg2 b21) (neg2 b58) b59 (neg2 b10) (neg2 b9)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c191 (neg2 b10) (neg2 b12) (neg2 b21)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b23 : v 23 := u16x0 (d17724 v h) (neg2 b100) b319 b367 b32 b313 b361 (neg2 b87) (neg2 b101) (neg2 b86) b592 b588 b608 b364 (neg2 b61) (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  exact u9x9 (d15847 v h) b19 (neg2 b100) (neg2 b86) b22 (neg2 b61) b550 b606 b603 b547

theorem d17727 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 280 ∨ v 592 ∨ v 588 ∨ ¬ v 29 ∨ v 104 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 20 ∨ ¬ v 61 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b94 : ¬ v 94 := u9x0 (d17683 v h) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b87 : ¬ v 87 := u17x0 (d17726 v h) (neg2 b86) b280 b592 b588 (neg2 b29) b104 (neg2 b3) (neg2 b78) b6 (neg2 b20) (neg2 b61) (neg2 b21) (neg2 b58) b59 (neg2 b10) (neg2 b9)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  exact u9x9 (d17718 v h) (neg2 b20) b218 b213 b212 b217 (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)

theorem d17728 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 286 ∨ v 333 ∨ v 285 ∨ v 26 ∨ v 334 ∨ v 283 ∨ v 331 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b329 : ¬ v 329 := u7x4 (d10072 v h) (neg2 b87) b26 b334 b331 b333 b330
  have b281 : ¬ v 281 := u7x2 (d10016 v h) (neg2 b87) b26 b286 b283 b282 b285
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u3x3 (d8262 v h) (neg2 b78) b414 b413

theorem d17730 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 327 ∨ v 279 ∨ v 280 ∨ v 25 ∨ v 328 ∨ v 1 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b275 : ¬ v 275 := u7x6 (d10010 v h) (neg2 b87) b25 b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10067 v h) (neg2 b87) b25 b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d17731 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 87 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b218 : v 218 := u6x2 (d9861 v h) (neg2 b78) (neg2 b72) b219 b8 b217
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d17732 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 33 ∨ v 608 ∨ v 25 ∨ ¬ v 102 ∨ v 17 ∨ ¬ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b323 : ¬ v 323 := u9x1 (d10541 v h) b17 b33 (neg2 b102) (neg2 b93) b612 b24 b575 b576
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  exact u3x3 h.g35.c3080 (neg2 b578) (neg2 b365) b24

theorem d17733 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 29 ∨ v 104 ∨ ¬ v 102 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b86 : ¬ v 86 := u16x0 (d17727 v h) b280 b592 b588 (neg2 b29) b104 (neg2 b3) (neg2 b78) b6 (neg2 b20) (neg2 b61) (neg2 b21) (neg2 b58) b59 (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : v 101 := u7x0 (d17731 v h) b87 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b10) (neg2 b9)
  have b24 : v 24 := u10x0 (d17732 v h) (neg2 b101) (neg2 b93) b33 b608 b25 (neg2 b102) b17 (neg2 b444) (neg2 b58)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b183 : v 183 := u6x3 (d9837 v h) (neg2 b78) (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d17734 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 25 ∨ v 328 ∨ v 243 ∨ v 325 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b280 : v 280 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b101 : ¬ v 101 := u3x1 h.g15.c1330 (neg2 b280) b25
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b94 : v 94 := u7x1 (d17720 v h) b101 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b87 : v 87 := u7x1 (d17731 v h) b101 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b10) (neg2 b9)
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b323 : ¬ v 323 := u7x6 (d10067 v h) (neg2 b87) b25 b328 b325 b324 b327
  have b393 : ¬ v 393 := u2x0 h.g23.c2100 b44
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  exact u5x5 (d9718 v h) b59 (neg2 b378) b393 b394 b7

theorem d17735 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 212 ∨ v 192 ∨ v 177 ∨ v 172 ∨ ¬ v 33 ∨ v 604 ∨ v 5 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b214 : v 214 := u8x2 (d14926 v h) (neg2 b9) (neg2 b14) (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b35 : v 35 := u5x0 (d8224 v h) b193 b172 b192 (neg2 b444)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b606 : v 606 := u6x5 (d10260 v h) (neg2 b281) b18 (neg2 b100) b604 b603
  have b365 : ¬ v 365 := u3x1 h.g35.c3080 (neg2 b578) b24
  exact u2x2 h.g38.c3370 (neg2 b606) b365

theorem d17736 (v : Nat → Prop) (h : Inputs v) : v 375 ∨ v 24 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 608 ∨ v 25 ∨ v 17 ∨ v 576 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b375 : ¬ v 375 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b610 : v 610 := u6x4 (d4432 v h) (neg2 b58) b375 b608 b25 (neg2 b101)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  exact u3x3 h.g35.c3080 (neg2 b578) (neg2 b365) b24

theorem d17737 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 104 ∨ v 243 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b33 : v 33 := u13x0 (d17733 v h) (neg2 b29) b104 (neg2 b102) (neg2 b3) (neg2 b78) b6 (neg2 b444) (neg2 b21) (neg2 b58) b59 (neg2 b10) (neg2 b9)
  have b280 : ¬ v 280 := u13x0 (d17734 v h) b25 b328 b243 b325 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b10) (neg2 b9)
  have b86 : ¬ v 86 := u16x0 (d17727 v h) b280 b592 b588 (neg2 b29) b104 (neg2 b3) (neg2 b78) b6 (neg2 b20) (neg2 b61) (neg2 b21) (neg2 b58) b59 (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : v 101 := u7x0 (d17731 v h) b87 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u17x0 (d17735 v h) b212 b192 b177 b172 (neg2 b33) b604 b5 (neg2 b3) b6 (neg2 b444) (neg2 b21) (neg2 b58) (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b184 : v 184 := u6x2 (d9837 v h) (neg2 b78) (neg2 b72) b183 b182 b6
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b24 : ¬ v 24 := u4x3 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21)
  have b375 : v 375 := u9x0 (d17736 v h) b24 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b317 : ¬ v 317 := u6x0 (d17538 v h) b24 b578 b550 (neg2 b58) (neg2 b444)
  exact u5x5 (d10255 v h) b317 (neg2 b100) b604 b603 b606

theorem d17738 (v : Nat → Prop) (h : Inputs v) : v 212 ∨ ¬ v 25 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 219 ∨ v 214 ∨ v 364 ∨ v 358 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : ¬ v 212 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b30 : ¬ v 30 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b25)
  have b311 : v 311 := u5x0 (d10207 v h) b582 b579 (neg2 b94) b580
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b353 : ¬ v 353 := u6x4 (d10099 v h) b30 (neg2 b94) b354 b355 b358
  have b550 : v 550 := u6x5 (d10144 v h) b23 (neg2 b311) (neg2 b86) b548 b547
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d17739 (v : Nat → Prop) (h : Inputs v) : v 280 ∨ ¬ v 136 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 219 ∨ v 214 ∨ v 29 ∨ v 364 ∨ v 358 ∨ v 328 ∨ v 194 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b280 : ¬ v 280 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b93 : ¬ v 93 := u8x1 (d17679 v h) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b25 : v 25 := u9x1 (d17683 v h) (neg2 b94) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b212 : v 212 := u15x0 (d17738 v h) (neg2 b25) (neg2 b86) (neg2 b94) b219 b214 b364 b358 (neg2 b3) (neg2 b78) (neg2 b444) (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b81 : v 81 := u11x8 (d17685 v h) (neg2 b212) (neg2 b25) b263 b29 b183 (neg2 b3) (neg2 b78) b6 (neg2 b10) (neg2 b9)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g5.c422 (neg2 b25) (neg2 b27) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d17740 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ v 243 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 615 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b44 : ¬ v 44 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b616 : ¬ v 616 := u3x0 h.g39.c3481 (neg2 b62) b44
  have b329 : ¬ v 329 := u5x1 (d10285 v h) b42 (neg2 b103) b615 b616
  have b426 : v 426 := u5x3 (d9909 v h) (neg2 b62) (neg2 b378) b8 b425
  exact u2x2 h.g25.c2227 (neg2 b426) b329

theorem d17741 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 280 ∨ ¬ v 94 ∨ v 219 ∨ v 214 ∨ v 29 ∨ v 364 ∨ v 358 ∨ v 328 ∨ v 194 ∨ ¬ v 78 ∨ v 6 ∨ v 60 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 138 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b136 : ¬ v 136 := u19x1 (d17739 v h) b280 (neg2 b86) (neg2 b94) b219 b214 b29 b364 b358 b328 b194 (neg2 b78) b6 (neg2 b444) (neg2 b21) (neg2 b68) (neg2 b2) (neg2 b10) (neg2 b9)
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d17742 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 25 ∨ v 182 ∨ v 177 ∨ v 5 ∨ ¬ v 87 ∨ ¬ v 94 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b179 : ¬ v 179 := u8x0 (d17670 v h) (neg2 b32) (neg2 b87) (neg2 b94) (neg2 b78) b18 b4 (neg2 b2)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b25) (neg2 b32)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b183 : v 183 := u6x3 (d9837 v h) (neg2 b78) (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d17743 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b444 : v 444 := u9x0 (d17719 v h) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b29 : ¬ v 29 := u14x0 (d17737 v h) b104 b243 (neg2 b3) (neg2 b78) b6 (neg2 b444) (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b94 : v 94 := u7x1 (d17720 v h) b101 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b87 : v 87 := u7x1 (d17731 v h) b101 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b10) (neg2 b9)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b103 : ¬ v 103 := u9x0 (d17740 v h) b243 b8 (neg2 b20) (neg2 b21) b615 (neg2 b378) (neg2 b2) (neg2 b9)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b26 : v 26 := u9x8 (d5824 v h) (neg2 b87) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b172 : ¬ v 172 := u20x0 (d17741 v h) b280 (neg2 b94) b219 b214 b29 b364 b358 b328 b194 (neg2 b78) b6 b60 (neg2 b444) (neg2 b21) (neg2 b68) b138 (neg2 b2) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b86 : ¬ v 86 := u8x0 (d17679 v h) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b25 : v 25 := u8x4 (d17730 v h) (neg2 b87) b327 b279 b280 b328 b1 (neg2 b58)
  have b32 : ¬ v 32 := u15x0 (d17742 v h) (neg2 b25) b182 b177 b5 (neg2 b87) (neg2 b94) (neg2 b3) (neg2 b78) b6 (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b81 : v 81 := u6x0 (d9893 v h) (neg2 b74) b264 b262 b29 b263
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b34 : ¬ v 34 := u4x3 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33)
  have b347 : ¬ v 347 := u7x3 (d10096 v h) (neg2 b87) b29 b352 b349 b351 b348
  exact u9x9 (d13822 v h) b508 b612 b347 b37 b34 (neg2 b102) b411 b507 b60

theorem d17744 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 328 ∨ v 280 ∨ v 25 ∨ v 1 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b94 : v 94 := u7x1 (d17720 v h) b101 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b87 : v 87 := u7x1 (d17731 v h) b101 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b10) (neg2 b9)
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d17745 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 87 ∨ v 328 ∨ v 280 ∨ v 25 ∨ ¬ v 95 ∨ v 1 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d17746 (v : Nat → Prop) (h : Inputs v) : v 327 ∨ ¬ v 86 ∨ v 328 ∨ v 280 ∨ v 25 ∨ ¬ v 243 ∨ v 1 ∨ v 17 ∨ v 7 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b327 : ¬ v 327 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b94 : ¬ v 94 := u9x0 (d17683 v h) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u4x2 (d10312 v h) (neg2 b243) b208 b206
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b279 : v 279 := u8x2 (d17730 v h) (neg2 b87) b327 b280 b25 b328 b1 (neg2 b58)
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b45 : v 45 := u3x2 h.g13.c1186 (neg2 b243) (neg2 b96)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d17747 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 328 ∨ v 280 ∨ v 592 ∨ v 588 ∨ ¬ v 29 ∨ ¬ v 243 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 20 ∨ ¬ v 61 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b104 : v 104 := u16x5 (d17727 v h) (neg2 b86) b280 b592 b588 (neg2 b29) (neg2 b3) (neg2 b78) b6 (neg2 b20) (neg2 b61) (neg2 b21) (neg2 b58) b59 (neg2 b10) (neg2 b9)
  have b327 : v 327 := u14x0 (d17746 v h) (neg2 b86) b328 b280 b25 (neg2 b243) b1 b17 b7 (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378)
  have b97 : v 97 := u2x1 h.g19.c1691 (neg2 b327)
  have b53 : v 53 := u3x2 h.g13.c1187 (neg2 b243) (neg2 b97)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b620 : ¬ v 620 := u3x0 h.g39.c3523 (neg2 b62) b52
  have b281 : ¬ v 281 := u5x0 (d10291 v h) b50 (neg2 b104) b620 b619
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  exact u2x2 h.g25.c2224 (neg2 b425) b281

theorem d17748 (v : Nat → Prop) (h : Inputs v) : v 328 ∨ v 280 ∨ ¬ v 29 ∨ ¬ v 243 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b328 : ¬ v 328 := fun z => rejected (Or.inl z)
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b101 : v 101 := u11x0 (d17744 v h) b328 b280 b25 b1 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b86 : ¬ v 86 := u19x0 (d17747 v h) b328 b280 b592 b588 (neg2 b29) (neg2 b243) (neg2 b3) (neg2 b78) b6 (neg2 b20) (neg2 b61) (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b2) (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b35 : v 35 := u5x0 (d8224 v h) b193 b172 b192 (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b329 : ¬ v 329 := u7x0 (d15336 v h) (neg2 b281) b6 b576 b548 (neg2 b376) b18
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b89 : v 89 := u6x0 (d10014 v h) (neg2 b281) b286 b283 b282 b285
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b47 : v 47 := u5x0 (d10172 v h) (neg2 b359) (neg2 b89) b559 b560
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b31 : v 31 := u3x2 h.g38.c3418 (neg2 b610) (neg2 b359)
  have b43 : ¬ v 43 := u4x2 h.g5.c465 (neg2 b27) (neg2 b31) (neg2 b47)
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d17749 (v : Nat → Prop) (h : Inputs v) : v 280 ∨ ¬ v 29 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b280 : ¬ v 280 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b444 : v 444 := u9x0 (d17719 v h) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b243 : v 243 := u11x0 (d17743 v h) (neg2 b78) b6 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b328 : v 328 := u16x0 (d17748 v h) b280 (neg2 b29) (neg2 b243) (neg2 b3) (neg2 b78) b6 (neg2 b444) (neg2 b21) (neg2 b58) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b101 : ¬ v 101 := u3x1 h.g19.c1702 (neg2 b328) b25
  have b94 : v 94 := u7x1 (d17720 v h) b101 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b87 : v 87 := u7x1 (d17731 v h) b101 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b10) (neg2 b9)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b275 : ¬ v 275 := u7x6 (d10010 v h) (neg2 b87) b25 b280 b277 b276 b279
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b281 : ¬ v 281 := u8x2 (d15899 v h) (neg2 b323) b19 b17 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b305 : v 305 := u5x0 (d10151 v h) b554 b552 b551 (neg2 b87)
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b30 : v 30 := u6x0 (d10211 v h) (neg2 b305) b582 b579 (neg2 b94) b580
  have b54 : v 54 := u8x0 (d15844 v h) (neg2 b9) b401 (neg2 b10) b433 (neg2 b380) b60 b59
  exact u4x4 h.g5.c492 (neg2 b27) (neg2 b30) (neg2 b51) (neg2 b54)

theorem d17750 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 103 ∨ ¬ v 29 ∨ v 17 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b45 : ¬ v 45 := u4x3 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43)
  have b24 : ¬ v 24 := u8x0 (d17540 v h) b410 (neg2 b9) (neg2 b44) b59 (neg2 b21) (neg2 b382) (neg2 b20)
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b365 : ¬ v 365 := u12x2 (d17571 v h) (neg2 b44) b18 (neg2 b275) (neg2 b9) b410 (neg2 b68) b17 b429 (neg2 b382) (neg2 b379) (neg2 b444)
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  exact u4x4 (d10279 v h) b365 (neg2 b103) b615 b616

theorem d17751 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b444 : v 444 := u9x0 (d17719 v h) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b64 : ¬ v 64 := u5x0 (d14913 v h) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b280 : v 280 := u12x0 (d17749 v h) (neg2 b29) (neg2 b78) b6 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b101 : ¬ v 101 := u3x1 h.g15.c1330 (neg2 b280) b25
  have b94 : v 94 := u7x1 (d17720 v h) b101 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b87 : v 87 := u7x1 (d17731 v h) b101 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b10) (neg2 b9)
  have b323 : v 323 := u11x0 (d17750 v h) (neg2 b103) (neg2 b29) b17 (neg2 b444) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b9)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b281 : ¬ v 281 := u8x2 (d15899 v h) (neg2 b323) b19 b17 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b305 : v 305 := u5x0 (d10151 v h) b554 b552 b551 (neg2 b87)
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b30 : v 30 := u6x0 (d10211 v h) (neg2 b305) b582 b579 (neg2 b94) b580
  have b54 : v 54 := u8x0 (d15844 v h) (neg2 b9) b401 (neg2 b10) b433 (neg2 b380) b60 b59
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  exact u4x4 h.g5.c492 (neg2 b27) (neg2 b30) (neg2 b51) (neg2 b54)

theorem d17752 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 243 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 591 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b53 : v 53 := u3x2 h.g13.c1187 (neg2 b243) (neg2 b97)
  have b52 : ¬ v 52 := u4x2 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b426 : ¬ v 426 := u2x0 h.g25.c2229 b52
  have b592 : ¬ v 592 := u3x0 h.g36.c3226 (neg2 b62) b52
  have b281 : ¬ v 281 := u5x0 (d10234 v h) b50 (neg2 b97) b592 b591
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  exact u2x2 h.g25.c2224 (neg2 b425) b281

theorem d17753 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ v 280 ∨ ¬ v 86 ∨ ¬ v 243 ∨ v 277 ∨ v 17 ∨ v 7 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b279 : v 279 := u7x5 (d10009 v h) b17 (neg2 b86) b280 b277 b276 (neg2 b275)
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b96 : v 96 := u2x1 h.g15.c1319 (neg2 b279)
  exact u3x3 h.g13.c1186 (neg2 b243) (neg2 b96) b45

theorem d17754 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 327 ∨ ¬ v 86 ∨ v 193 ∨ v 325 ∨ v 17 ∨ v 6 ∨ v 8 ∨ v 7 ∨ v 60 ∨ v 576 ∨ v 548 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b328 : v 328 := u7x2 (d10065 v h) b17 (neg2 b86) b325 b324 b327 (neg2 b323)
  have b281 : ¬ v 281 := u6x0 (d10147 v h) b18 (neg2 b86) b548 b547 b550
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b100 : ¬ v 100 := u3x1 h.g19.c1701 (neg2 b328) b17
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b35 : ¬ v 35 := u8x2 (d14895 v h) b281 (neg2 b377) (neg2 b378) b6 (neg2 b36) b8 b60
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b54 : v 54 := u8x0 (d15844 v h) (neg2 b9) b401 (neg2 b10) b433 (neg2 b380) b60 b59
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b38 : ¬ v 38 := u4x1 h.g6.c552 (neg2 b36) (neg2 b52) (neg2 b54)
  exact u2x2 h.g11.c967 (neg2 b192) b38

theorem d17755 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 6 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b444 : v 444 := u9x0 (d17719 v h) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b243 : v 243 := u11x0 (d17743 v h) (neg2 b78) b6 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b29 : ¬ v 29 := u11x0 (d17751 v h) (neg2 b78) b6 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u4x2 (d10312 v h) (neg2 b243) b208 b206
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b97 : ¬ v 97 := u9x0 (d17752 v h) (neg2 b243) b8 (neg2 b20) (neg2 b21) b591 (neg2 b378) (neg2 b2) (neg2 b9)
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b323 : ¬ v 323 := u19x0 (d17754 v h) b327 (neg2 b86) b193 b325 b17 b6 b8 b7 b60 b576 b548 b79 (neg2 b68) b59 (neg2 b378) b18 (neg2 b10) (neg2 b9)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b280 : v 280 := u12x1 (d17753 v h) b323 (neg2 b86) (neg2 b243) b277 b17 b7 (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b24 : ¬ v 24 := u8x0 (d17540 v h) b410 (neg2 b9) (neg2 b44) b59 (neg2 b21) (neg2 b382) (neg2 b20)
  have b365 : ¬ v 365 := u3x1 h.g32.c2783 (neg2 b550) b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b616 : v 616 := u4x3 (d10279 v h) b365 (neg2 b103) b615
  exact u2x2 h.g39.c3476 (neg2 b616) b66

theorem d17756 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 78 ∨ v 6 ∨ ¬ v 444 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b14 : v 14 := u15x0 (d14426 v h) b26 b4 (neg2 b29) (neg2 b21) b333 b285 b18 b80 (neg2 b444) b8 (neg2 b85) b153 b6 b148
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  exact u10x10 (d6592 v h) b78 (neg2 b21) b26 b149 b154 b153 (neg2 b29) (neg2 b61) b148 b18

theorem d17757 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 87 ∨ v 361 ∨ v 313 ∨ v 316 ∨ v 364 ∨ ¬ v 93 ∨ v 576 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b359 : ¬ v 359 := u6x3 (d10108 v h) (neg2 b87) b31 b364 b361 b360
  have b311 : ¬ v 311 := u6x5 (d10052 v h) (neg2 b87) b31 b316 b312 b313
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d17758 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b444 : v 444 := u9x0 (d17719 v h) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u10x0 (d17755 v h) b6 (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b29 : ¬ v 29 := u10x0 (d17756 v h) b78 b6 (neg2 b444) (neg2 b21) (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b100 : ¬ v 100 := u2x1 h.g9.c806 (neg2 b149)
  exact u2x2 h.g10.c929 (neg2 b179) b100

theorem d17759 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 280 ∨ v 25 ∨ v 1 ∨ ¬ v 78 ∨ v 29 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  exact u11x11 (d17744 v h) b101 b328 b280 b25 b1 (neg2 b78) (neg2 b20) (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)

theorem d17760 (v : Nat → Prop) (h : Inputs v) : v 280 ∨ v 25 ∨ v 1 ∨ v 17 ∨ ¬ v 78 ∨ v 29 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b280 : ¬ v 280 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b243 : v 243 := u13x0 (d17759 v h) b280 b25 b1 (neg2 b78) b29 (neg2 b20) (neg2 b21) (neg2 b58) (neg2 b378) (neg2 b2) (neg2 b10) (neg2 b9)
  have b97 : ¬ v 97 := u9x0 (d17752 v h) (neg2 b243) b8 (neg2 b20) (neg2 b21) b591 (neg2 b378) (neg2 b2) (neg2 b9)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u7x0 (d17720 v h) b94 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b207 : v 207 := u4x2 (d10312 v h) (neg2 b243) b208 b206
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b86 : ¬ v 86 := u14x1 (d17746 v h) b327 b328 b280 b25 (neg2 b243) b1 b17 b7 (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d17761 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 6 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b280 : v 280 := u14x0 (d17760 v h) b25 b1 b17 (neg2 b78) b29 (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378) (neg2 b2) (neg2 b10) (neg2 b9)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b101 : ¬ v 101 := u3x1 h.g15.c1330 (neg2 b280) b25
  have b243 : v 243 := u9x1 (d17740 v h) (neg2 b103) b8 (neg2 b20) (neg2 b21) b615 (neg2 b378) (neg2 b2) (neg2 b9)
  have b94 : v 94 := u7x1 (d17720 v h) b101 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d17762 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b444 : v 444 := u9x0 (d17719 v h) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b6 : v 6 := u9x0 (d17758 v h) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b78 : ¬ v 78 := u11x0 (d17761 v h) (neg2 b6) (neg2 b27) (neg2 b20) (neg2 b21) (neg2 b68) b59 (neg2 b378) (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b103 : ¬ v 103 := u9x0 (d17740 v h) b243 b8 (neg2 b20) (neg2 b21) b615 (neg2 b378) (neg2 b2) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  exact u9x9 (d17757 v h) b31 (neg2 b87) b361 b313 b316 b364 (neg2 b93) b576 b575

theorem d17763 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 328 ∨ ¬ v 102 ∨ v 280 ∨ v 8 ∨ v 25 ∨ v 26 ∨ v 1 ∨ ¬ v 78 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b218 : v 218 := u6x2 (d9861 v h) (neg2 b78) (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u7x2 (d10018 v h) (neg2 b86) b18 b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10074 v h) (neg2 b86) b18 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d17765 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 87 ∨ v 7 ∨ v 8 ∨ ¬ v 78 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b219 : v 219 := u6x3 (d9861 v h) (neg2 b78) (neg2 b72) b218 b8 b217
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d17767 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 87 ∨ ¬ v 101 ∨ v 26 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  exact u9x9 (d17728 v h) (neg2 b87) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)

theorem d17769 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 285 ∨ v 333 ∨ v 334 ∨ v 286 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b329 : ¬ v 329 := u7x4 (d10074 v h) (neg2 b86) b18 b334 b331 b333 b330
  have b281 : ¬ v 281 := u7x2 (d10018 v h) (neg2 b86) b18 b286 b283 b282 b285
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u3x3 (d8262 v h) (neg2 b78) b414 b413

theorem d17771 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 100 ∨ v 79 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b182 : v 182 := u6x4 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b6
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d17772 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 100 ∨ v 79 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b183 : v 183 := u6x3 (d9837 v h) (neg2 b78) (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d17773 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 86 ∨ v 333 ∨ v 285 ∨ v 26 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  exact u9x9 (d17769 v h) (neg2 b86) b285 b333 b334 b286 b283 b331 (neg2 b78) b18

theorem d17774 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 280 ∨ v 8 ∨ v 79 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b93 : v 93 := u9x0 (d17771 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b86 : v 86 := u9x0 (d17772 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b101 : ¬ v 101 := u9x0 (d17773 v h) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18
  have b328 : v 328 := u16x1 (d17763 v h) b101 (neg2 b102) b280 b8 b25 b26 b1 (neg2 b78) b444 (neg2 b58) b443 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b33 : v 33 := u3x2 h.g19.c1703 (neg2 b328) (neg2 b102)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b454 : ¬ v 454 := u2x0 h.g26.c2344 b50
  have b286 : ¬ v 286 := u3x0 h.g15.c1377 (neg2 b104) b50
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b334 : v 334 := u9x3 (d17769 v h) (neg2 b86) b285 b333 b286 b283 b331 (neg2 b78) b18
  have b281 : ¬ v 281 := u7x2 (d10018 v h) (neg2 b86) b18 b286 b283 b282 b285
  have b34 : v 34 := u3x2 h.g19.c1748 (neg2 b334) (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b35 : ¬ v 35 := u8x2 (d14895 v h) b281 (neg2 b377) (neg2 b378) b6 (neg2 b36) b8 b60
  have b61 : v 61 := u8x0 (d15801 v h) b17 (neg2 b34) b450 b454 (neg2 b376) (neg2 b33) b18
  have b508 : v 508 := u11x1 (d15813 v h) (neg2 b58) (neg2 b36) b8 (neg2 b3) (neg2 b20) b444 b425 b60 (neg2 b33) b18
  exact u3x3 h.g29.c2555 (neg2 b508) (neg2 b61) b35

theorem d17775 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 79 ∨ v 6 ∨ v 26 ∨ ¬ v 29 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 207 ∨ v 21 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b100 : v 100 := u9x1 (d17771 v h) b93 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u9x9 (d17769 v h) (neg2 b86) b285 b333 b334 b286 b283 b331 (neg2 b78) b18

theorem d17776 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b85 : ¬ v 85 := u8x5 (d14573 v h) b4 b411 b18 b544 b444 b6 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b243 : ¬ v 243 := u14x0 (d17775 v h) b79 b6 b26 (neg2 b29) b283 b331 (neg2 b78) b207 b21 (neg2 b58) b18 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b93 : v 93 := u9x0 (d17771 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b86 : v 86 := u9x0 (d17772 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b280 : v 280 := u17x1 (d17774 v h) b243 b8 b79 b6 (neg2 b29) (neg2 b20) (neg2 b3) (neg2 b78) b444 b21 (neg2 b58) (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b33 : v 33 := u3x2 h.g15.c1331 (neg2 b280) (neg2 b102)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b41 : ¬ v 41 := u4x2 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b45)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b453 : ¬ v 453 := u2x0 h.g26.c2341 b42
  have b334 : ¬ v 334 := u3x0 h.g19.c1749 (neg2 b103) b42
  have b328 : ¬ v 328 := u3x0 h.g19.c1704 (neg2 b103) b41
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b329 : ¬ v 329 := u7x4 (d10074 v h) (neg2 b86) b18 b334 b331 b333 b330
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b413 : v 413 := u3x2 (d8262 v h) (neg2 b78) b414
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b287 : ¬ v 287 := u3x1 h.g24.c2184 (neg2 b413) b6
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b43) (neg2 b44)
  have b61 : v 61 := u9x0 (d17333 v h) b453 (neg2 b9) b461 (neg2 b379) (neg2 b376) b18 b21 (neg2 b2)
  exact u6x6 (d16481 v h) (neg2 b275) (neg2 b61) b19 b444 b17 (neg2 b68)

theorem d17777 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 29 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b85 : ¬ v 85 := u8x5 (d14573 v h) b4 b411 b18 b544 b444 b6 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b243 : ¬ v 243 := u14x0 (d17775 v h) b79 b6 b26 (neg2 b29) b283 b331 (neg2 b78) b207 b21 (neg2 b58) b18 (neg2 b10) (neg2 b9)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b93 : v 93 := u9x0 (d17771 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b86 : v 86 := u9x0 (d17772 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b8 : v 8 := u13x0 (d17776 v h) b6 (neg2 b29) (neg2 b20) (neg2 b78) b444 b21 (neg2 b68) (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17778 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 79 ∨ v 100 ∨ v 27 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  exact u4x4 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29) (neg2 b30)

theorem d17779 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 334 ∨ v 286 ∨ v 100 ∨ v 27 ∨ v 5 ∨ ¬ v 29 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  exact u9x9 (d17769 v h) (neg2 b86) b285 b333 b334 b286 b283 b331 (neg2 b78) b18

theorem d17780 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 100 ∨ v 8 ∨ v 27 ∨ v 5 ∨ v 26 ∨ ¬ v 29 ∨ ¬ v 78 ∨ v 444 ∨ v 443 ∨ ¬ v 68 ∨ v 18 ∨ v 4 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b86 : ¬ v 86 := u13x0 (d17779 v h) b334 b286 b100 b27 b5 (neg2 b29) b283 b331 (neg2 b78) (neg2 b68) b18 (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b85 : ¬ v 85 := u9x4 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 b333 b285 b330 b282
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b79 : ¬ v 79 := u6x0 (d9813 v h) (neg2 b73) b149 b147 b148 b18
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d17781 (v : Nat → Prop) (h : Inputs v) : v 280 ∨ v 101 ∨ v 243 ∨ v 8 ∨ ¬ v 6 ∨ v 25 ∨ v 26 ∨ ¬ v 20 ∨ v 1 ∨ ¬ v 78 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b280 : ¬ v 280 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b328 : v 328 := u16x1 (d17763 v h) b101 (neg2 b102) b280 b8 b25 b26 b1 (neg2 b78) b444 (neg2 b58) b443 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b33 : v 33 := u3x2 h.g19.c1703 (neg2 b328) (neg2 b102)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b51 : ¬ v 51 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b53)
  have b275 : ¬ v 275 := u7x6 (d10009 v h) b17 (neg2 b86) b280 b277 b276 b279
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d17782 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 8 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b101 : ¬ v 101 := u14x0 (d17780 v h) b100 b8 b27 b5 b26 (neg2 b29) (neg2 b78) b444 b443 (neg2 b68) b18 b4 (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b280 : v 280 := u18x0 (d17781 v h) b101 b243 b8 (neg2 b6) b25 b26 (neg2 b20) b1 (neg2 b78) b444 (neg2 b58) b443 b59 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b33 : v 33 := u3x2 h.g15.c1331 (neg2 b280) (neg2 b102)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b19 : v 19 := u12x10 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b27
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b23 : v 23 := u11x0 (d5087 v h) b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)
  exact u4x4 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d17783 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 27 ∨ v 5 ∨ v 26 ∨ ¬ v 29 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 207 ∨ v 21 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  exact u9x9 (d17769 v h) (neg2 b86) b285 b333 b334 b286 b283 b331 (neg2 b78) b18

theorem d17784 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 444 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : v 6 := u12x0 (d17777 v h) (neg2 b29) (neg2 b20) (neg2 b78) b444 b21 (neg2 b68) (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b243 : ¬ v 243 := u13x0 (d17783 v h) b27 b5 b26 (neg2 b29) b283 b331 (neg2 b78) b207 b21 (neg2 b68) b18 (neg2 b9)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b8 : v 8 := u15x1 (d17782 v h) b243 (neg2 b6) (neg2 b29) (neg2 b20) (neg2 b78) b444 b21 b443 (neg2 b68) b59 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b86 : ¬ v 86 := u8x0 (d17679 v h) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d17785 (v : Nat → Prop) (h : Inputs v) : v 334 ∨ v 285 ∨ v 333 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 86 ∨ v 243 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ ¬ v 377 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b334 : ¬ v 334 := fun z => rejected (Or.inl z)
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b286 : v 286 := u9x4 (d17769 v h) (neg2 b86) b285 b333 b334 b283 b331 (neg2 b78) b18
  have b329 : ¬ v 329 := u7x4 (d10074 v h) (neg2 b86) b18 b334 b331 b333 b330
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d17786 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 5 ∨ ¬ v 12 ∨ v 203 ∨ v 79 ∨ v 204 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b54 : ¬ v 54 := u4x3 h.g3.c303 (neg2 b10) (neg2 b12) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b202 : ¬ v 202 := u2x0 h.g11.c995 b54
  exact u6x6 (d9852 v h) b79 (neg2 b77) b203 b204 b202 b51

theorem d17787 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 334 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 86 ∨ v 243 ∨ ¬ v 94 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ ¬ v 377 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  exact u13x13 (d17785 v h) b334 b285 b333 (neg2 b5) b6 (neg2 b86) b243 b283 b331 (neg2 b78) (neg2 b377) b18 (neg2 b9)

theorem d17788 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 6 ∨ v 79 ∨ ¬ v 86 ∨ v 243 ∨ ¬ v 94 ∨ ¬ v 78 ∨ v 21 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b182 : v 182 := u6x4 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b6
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b53 : ¬ v 53 := u8x0 (d17786 v h) (neg2 b5) (neg2 b12) b203 b79 b204 (neg2 b10) (neg2 b9)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b26 : v 26 := u13x0 (d17787 v h) b334 (neg2 b5) b6 (neg2 b86) b243 (neg2 b94) b283 b331 (neg2 b78) (neg2 b377) b18 (neg2 b9)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b46 : ¬ v 46 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b197 : ¬ v 197 := u2x0 h.g11.c981 b46
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d17790 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 93 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  exact u9x9 (d17769 v h) (neg2 b86) b285 b333 b334 b286 b283 b331 (neg2 b78) b18

theorem d17791 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 5 ∨ v 8 ∨ v 6 ∨ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b374 : ¬ v 374 := u7x0 (d15167 v h) b5 b21 b443 b508 b444 b33
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  have b35 : v 35 := u7x1 (d15166 v h) (neg2 b375) b5 b443 b508 b444 b33
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  exact u5x5 (d5657 v h) b18 b444 b443 (neg2 b329) (neg2 b281)

theorem d17792 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 280 ∨ v 8 ∨ ¬ v 93 ∨ ¬ v 86 ∨ v 508 ∨ ¬ v 20 ∨ v 325 ∨ v 277 ∨ v 283 ∨ ¬ v 3 ∨ v 444 ∨ ¬ v 58 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b425 : v 425 := u11x7 (d15813 v h) (neg2 b58) b508 (neg2 b36) b8 (neg2 b3) (neg2 b20) b444 b60 (neg2 b33) b18
  have b328 : v 328 := u8x3 (d17679 v h) (neg2 b86) (neg2 b93) b280 b325 b277 b17 (neg2 b58)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b286 : v 286 := u7x3 (d10018 v h) (neg2 b86) b18 (neg2 b281) b283 b282 b285
  have b103 : ¬ v 103 := u3x1 h.g19.c1704 (neg2 b328) b41
  exact u2x2 h.g15.c1371 (neg2 b286) b103

theorem d17793 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 333 ∨ v 285 ∨ v 6 ∨ ¬ v 86 ∨ v 243 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ ¬ v 377 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b334 : v 334 := u13x0 (d17785 v h) b285 b333 (neg2 b5) b6 (neg2 b86) b243 b283 b331 (neg2 b78) (neg2 b377) b18 (neg2 b9)
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b286 : ¬ v 286 := u3x0 h.g15.c1377 (neg2 b104) b50
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b281 : ¬ v 281 := u7x2 (d10018 v h) (neg2 b86) b18 b286 b283 b282 b285
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2213 (neg2 b421) b281

theorem d17794 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 5 ∨ v 304 ∨ v 6 ∨ v 29 ∨ ¬ v 20 ∨ ¬ v 3 ∨ v 444 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b33 : v 33 := u10x0 (d17791 v h) b5 b8 b6 b29 b444 b21 (neg2 b68) (neg2 b378) b18
  have b425 : v 425 := u11x7 (d15813 v h) (neg2 b58) b508 (neg2 b36) b8 (neg2 b3) (neg2 b20) b444 b60 (neg2 b33) b18
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b41 : ¬ v 41 := u4x2 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b44)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u7x2 (d10040 v h) b21 (neg2 b86) b301 b300 b303 b304
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d17795 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 29 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : v 93 := u13x0 (d17788 v h) b6 b79 (neg2 b86) b243 (neg2 b94) (neg2 b78) b21 (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b34 : v 34 := u8x0 (d17790 v h) (neg2 b93) (neg2 b86) (neg2 b102) b283 b331 (neg2 b78) b18
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b5 : ¬ v 5 := u13x0 (d17793 v h) b333 b285 b6 (neg2 b86) b243 b283 b331 (neg2 b78) (neg2 b377) b18 (neg2 b2) (neg2 b9)
  have b8 : v 8 := u12x0 (d17794 v h) b5 b304 b6 b29 (neg2 b20) (neg2 b3) b444 b21 (neg2 b68) (neg2 b378) b18
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17796 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 328 ∨ v 280 ∨ ¬ v 14 ∨ ¬ v 6 ∨ v 79 ∨ v 189 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 508 ∨ v 325 ∨ v 277 ∨ ¬ v 3 ∨ v 444 ∨ v 21 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b17 : v 17 := u9x7 (d17683 v h) (neg2 b94) b25 (neg2 b86) b280 b328 b325 b277 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  exact u11x11 (d13584 v h) (neg2 b377) b576 b548 b508 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)

theorem d17797 (v : Nat → Prop) (h : Inputs v) : v 328 ∨ v 280 ∨ v 8 ∨ ¬ v 11 ∨ ¬ v 6 ∨ v 79 ∨ v 189 ∨ ¬ v 102 ∨ ¬ v 172 ∨ v 101 ∨ ¬ v 94 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b328 : ¬ v 328 := fun z => rejected (Or.inl z)
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b30 : v 30 := u17x0 (d17796 v h) b328 b280 (neg2 b14) (neg2 b6) b79 b189 (neg2 b86) (neg2 b94) b508 b325 b277 (neg2 b3) b444 b21 (neg2 b58) b443
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b25 : v 25 := u16x5 (d17763 v h) b101 b328 (neg2 b102) b280 b8 b26 b1 (neg2 b78) b444 (neg2 b58) b443 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  exact u9x9 (d17769 v h) (neg2 b86) b285 b333 b334 b286 b283 b331 (neg2 b78) b18

theorem d17798 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 11 ∨ v 203 ∨ ¬ v 6 ∨ v 79 ∨ v 204 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b51 : ¬ v 51 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53)
  have b202 : v 202 := u6x4 (d9852 v h) b79 (neg2 b77) b203 b204 b51
  exact u2x2 h.g11.c995 (neg2 b202) b54

theorem d17799 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 11 ∨ v 198 ∨ ¬ v 6 ∨ v 79 ∨ v 199 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b43 : ¬ v 43 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b197 : v 197 := u6x4 (d9848 v h) b79 (neg2 b76) b198 b199 b43
  exact u2x2 h.g11.c981 (neg2 b197) b46

theorem d17800 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 6 ∨ v 79 ∨ ¬ v 172 ∨ v 101 ∨ v 243 ∨ ¬ v 94 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ ¬ v 58 ∨ v 443 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b53 : ¬ v 53 := u8x0 (d17798 v h) (neg2 b11) b203 (neg2 b6) b79 b204 (neg2 b10) (neg2 b9)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b45 : ¬ v 45 := u8x0 (d17799 v h) (neg2 b11) b198 (neg2 b6) b79 b199 (neg2 b10) (neg2 b9)
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b61 : v 61 := u5x0 (d9936 v h) (neg2 b379) b21 b461 b462
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b8 : v 8 := u22x2 (d17797 v h) b328 b280 (neg2 b11) (neg2 b6) b79 b189 (neg2 b102) (neg2 b172) b101 (neg2 b94) b508 (neg2 b3) (neg2 b78) b444 b21 (neg2 b58) b443 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  exact u9x9 (d17683 v h) (neg2 b94) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17801 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 5 ∨ v 508 ∨ v 444 ∨ v 21 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b374 : ¬ v 374 := u7x0 (d15167 v h) b5 b21 b443 b508 b444 b33
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g26.c2312 (neg2 b445) (neg2 b299) b21

theorem d17802 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 93 ∨ ¬ v 6 ∨ ¬ v 86 ∨ v 243 ∨ v 63 ∨ ¬ v 20 ∨ v 325 ∨ v 277 ∨ v 283 ∨ ¬ v 3 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b425 : v 425 := u11x7 (d15813 v h) (neg2 b58) b508 (neg2 b36) b8 (neg2 b3) (neg2 b20) b444 b60 (neg2 b33) b18
  have b280 : v 280 := u14x1 (d17792 v h) (neg2 b33) b8 (neg2 b93) (neg2 b86) b508 (neg2 b20) b325 b277 b283 (neg2 b3) b444 (neg2 b58) b18
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b43 : ¬ v 43 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b45)
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  exact u8x8 (d15644 v h) b43 b63 (neg2 b34) b522 b390 (neg2 b2) (neg2 b377) b59

theorem d17803 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 10 ∨ ¬ v 93 ∨ ¬ v 6 ∨ ¬ v 86 ∨ v 243 ∨ v 63 ∨ ¬ v 20 ∨ v 325 ∨ v 277 ∨ v 283 ∨ ¬ v 3 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 18 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b8 : v 8 := u20x0 (d17802 v h) (neg2 b33) (neg2 b34) (neg2 b93) (neg2 b6) (neg2 b86) b243 b63 (neg2 b20) b325 b277 b283 (neg2 b3) b444 (neg2 b58) b443 b59 b18 (neg2 b2) (neg2 b10)
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d17804 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 78 ∨ v 444 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b29 : ¬ v 29 := u11x0 (d17784 v h) (neg2 b20) (neg2 b78) b444 (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b6 : v 6 := u12x0 (d17795 v h) b29 (neg2 b20) (neg2 b78) b444 b21 (neg2 b68) (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b93 : v 93 := u19x0 (d17800 v h) (neg2 b6) b79 (neg2 b172) b101 b243 (neg2 b94) b508 (neg2 b20) (neg2 b3) (neg2 b78) b444 b21 (neg2 b58) b443 b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b34 : v 34 := u8x0 (d17790 v h) (neg2 b93) (neg2 b86) (neg2 b102) b283 b331 (neg2 b78) b18
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  exact u19x19 (d17803 v h) (neg2 b33) (neg2 b34) (neg2 b10) (neg2 b93) (neg2 b6) (neg2 b86) b243 b63 (neg2 b20) b325 b277 b283 (neg2 b3) b444 (neg2 b58) b443 b59 b18 (neg2 b2)

theorem d17805 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 6 ∨ v 20 ∨ ¬ v 78 ∨ v 207 ∨ v 444 ∨ v 21 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b85 : ¬ v 85 := u8x5 (d14573 v h) b4 b411 b18 b544 b444 b6 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b243 : ¬ v 243 := u14x0 (d17775 v h) b79 b6 b26 (neg2 b29) b283 b331 (neg2 b78) b207 b21 (neg2 b58) b18 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b93 : v 93 := u9x0 (d17771 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b86 : v 86 := u9x0 (d17772 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : ¬ v 101 := u9x0 (d17773 v h) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d17806 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 20 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ v 443 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b29 : ¬ v 29 := u12x0 (d17805 v h) b6 b20 (neg2 b78) b207 b444 b21 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : v 79 := u13x2 (d17788 v h) b93 b6 (neg2 b86) b243 (neg2 b94) (neg2 b78) b21 (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  exact u3x3 h.g8.c755 (neg2 b136) (neg2 b79) b18

theorem d17807 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 100 ∨ v 27 ∨ v 26 ∨ ¬ v 29 ∨ v 5 ∨ v 20 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 207 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b79 : ¬ v 79 := u3x1 h.g8.c755 (neg2 b136) b18
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : ¬ v 101 := u9x0 (d17773 v h) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d17808 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 20 ∨ ¬ v 78 ∨ v 444 ∨ v 21 ∨ v 443 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b6 : v 6 := u11x0 (d17806 v h) b20 (neg2 b78) b444 b21 b443 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b243 : ¬ v 243 := u13x0 (d17783 v h) b27 b5 b26 (neg2 b29) b283 b331 (neg2 b78) b207 b21 (neg2 b68) b18 (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b86 : ¬ v 86 := u14x0 (d17807 v h) b100 b27 b26 (neg2 b29) b5 b20 b283 b331 (neg2 b78) b207 (neg2 b68) b18 (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b85 : ¬ v 85 := u9x4 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 b333 b285 b330 b282
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  exact u3x3 h.g8.c755 (neg2 b136) (neg2 b79) b18

theorem d17809 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 444 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b20 : ¬ v 20 := u10x0 (d17804 v h) (neg2 b78) b444 (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b6 : v 6 := u11x0 (d17806 v h) b20 (neg2 b78) b444 b21 b443 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u11x0 (d17808 v h) b20 (neg2 b78) b444 b21 b443 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b19 : v 19 := u12x7 (d13453 v h) b20 b547 b508 b443 b575 b21 b444 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d17810 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 60 ∨ v 334 ∨ v 286 ∨ v 333 ∨ v 285 ∨ ¬ v 85 ∨ v 411 ∨ v 18 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b283 : ¬ v 283 := u3x0 h.g15.c1353 (neg2 b79) b18
  have b331 : ¬ v 331 := u3x0 h.g19.c1725 (neg2 b79) b18
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d17811 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 79 ∨ v 179 ∨ v 189 ∨ ¬ v 29 ∨ v 187 ∨ v 177 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d17812 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b78 : ¬ v 78 := u9x0 (d17809 v h) b444 (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b79 : ¬ v 79 := u10x0 (d17810 v h) b60 b334 b286 b333 b285 (neg2 b85) b411 b18 b4
  have b14 : ¬ v 14 := u10x0 (d17811 v h) b79 b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d17813 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 325 ∨ v 277 ∨ ¬ v 93 ∨ ¬ v 86 ∨ ¬ v 3 ∨ ¬ v 102 ∨ ¬ v 20 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17814 (v : Nat → Prop) (h : Inputs v) : v 280 ∨ ¬ v 87 ∨ v 279 ∨ v 327 ∨ v 25 ∨ v 1 ∨ v 243 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 58 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b280 : ¬ v 280 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b328 : v 328 := u8x5 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b1 (neg2 b58)
  have b275 : ¬ v 275 := u7x6 (d10010 v h) (neg2 b87) b25 b280 b277 b276 b279
  have b104 : v 104 := u2x1 h.g19.c1698 (neg2 b328)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  exact u2x2 h.g23.c2092 (neg2 b390) b51

theorem d17815 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ v 333 ∨ ¬ v 86 ∨ v 331 ∨ v 243 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 27 ∨ v 60 ∨ ¬ v 377 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  have b334 : ¬ v 334 := u3x0 h.g19.c1749 (neg2 b103) b42
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b329 : ¬ v 329 := u7x4 (d10074 v h) (neg2 b86) b18 b334 b331 b333 b330
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  exact u2x2 h.g25.c2216 (neg2 b422) b329

theorem d17816 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 100 ∨ v 243 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 27 ∨ v 60 ∨ v 79 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b86 : v 86 := u9x0 (d17772 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b93 : v 93 := u9x0 (d17771 v h) b100 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b103 : ¬ v 103 := u13x0 (d17815 v h) b333 (neg2 b86) b331 b243 (neg2 b29) b6 (neg2 b27) b60 (neg2 b377) b18 (neg2 b2) (neg2 b9)
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b334 : v 334 := u9x3 (d17769 v h) (neg2 b86) b285 b333 b286 b283 b331 (neg2 b78) b18
  have b281 : ¬ v 281 := u7x2 (d10018 v h) (neg2 b86) b18 b286 b283 b282 b285
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  exact u2x2 h.g25.c2218 (neg2 b422) b51

theorem d17817 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 27 ∨ v 60 ∨ v 79 ∨ v 21 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b78 : ¬ v 78 := u13x0 (d17816 v h) b100 b243 (neg2 b29) b6 (neg2 b27) b60 b79 (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u10x0 (d17811 v h) b79 b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d17818 (v : Nat → Prop) (h : Inputs v) : v 333 ∨ v 286 ∨ v 334 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 243 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 27 ∨ v 60 ∨ ¬ v 377 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b333 : ¬ v 333 := fun z => rejected (Or.inl z)
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b285 : v 285 := u9x1 (d17769 v h) (neg2 b86) b333 b334 b286 b283 b331 (neg2 b78) b18
  have b329 : ¬ v 329 := u7x4 (d10074 v h) (neg2 b86) b18 b334 b331 b333 b330
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b45 : v 45 := u3x2 h.g13.c1186 (neg2 b243) (neg2 b96)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b43 : ¬ v 43 := u4x2 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b45)
  exact u2x2 h.g25.c2215 (neg2 b421) b43

theorem d17819 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 6 ∨ ¬ v 27 ∨ v 60 ∨ v 79 ∨ v 21 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b243 : v 243 := u12x0 (d17817 v h) (neg2 b29) b6 (neg2 b27) b60 b79 b21 (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b100 : v 100 := u9x1 (d17771 v h) b93 b79 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b333 : v 333 := u14x0 (d17818 v h) b286 b334 b283 b331 (neg2 b78) (neg2 b86) (neg2 b243) (neg2 b29) b6 (neg2 b27) b60 (neg2 b377) b18
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  have b53 : v 53 := u3x2 h.g13.c1187 (neg2 b243) (neg2 b97)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b53)
  have b285 : ¬ v 285 := u3x0 h.g15.c1370 (neg2 b97) b50
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b281 : ¬ v 281 := u7x2 (d10018 v h) (neg2 b86) b18 b286 b283 b282 b285
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2213 (neg2 b421) b281

theorem d17820 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 136 ∨ ¬ v 86 ∨ ¬ v 78 ∨ v 214 ∨ v 243 ∨ v 6 ∨ v 63 ∨ v 548 ∨ v 79 ∨ v 21 ∨ ¬ v 58 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b94 : ¬ v 94 := u13x5 (d17788 v h) b93 b6 b79 (neg2 b86) b243 (neg2 b78) b21 (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b182 : v 182 := u6x4 (d9836 v h) b79 (neg2 b72) b184 b183 b6
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b7 : v 7 := u6x5 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b213
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b299 : ¬ v 299 := u6x4 (d4225 v h) b21 (neg2 b86) b548 (neg2 b347) b547
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  exact u9x9 (d16060 v h) b63 (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)

theorem d17821 (v : Nat → Prop) (h : Inputs v) : v 334 ∨ ¬ v 93 ∨ ¬ v 136 ∨ ¬ v 86 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 243 ∨ v 508 ∨ v 576 ∨ v 21 ∨ v 507 ∨ v 575 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b334 : ¬ v 334 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b34 : v 34 := u8x0 (d17790 v h) (neg2 b93) (neg2 b86) (neg2 b102) b283 b331 (neg2 b78) b18
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b286 : v 286 := u9x4 (d17769 v h) (neg2 b86) b285 b333 b334 b283 b331 (neg2 b78) b18
  have b329 : ¬ v 329 := u7x4 (d10074 v h) (neg2 b86) b18 b334 b331 b333 b330
  have b103 : v 103 := u2x1 h.g15.c1371 (neg2 b286)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b413 : v 413 := u3x2 (d8262 v h) (neg2 b78) b414
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b82 : ¬ v 82 := u3x1 h.g8.c758 (neg2 b136) b42
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b299 : ¬ v 299 := u7x2 (d10040 v h) b21 (neg2 b86) b301 b300 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d17822 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 78 ∨ v 214 ∨ v 243 ∨ v 6 ∨ v 63 ∨ v 60 ∨ v 576 ∨ v 548 ∨ v 79 ∨ v 21 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b93 : v 93 := u16x0 (d17820 v h) (neg2 b136) (neg2 b86) (neg2 b78) b214 b243 b6 b63 b548 b79 b21 (neg2 b58) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b34 : v 34 := u8x0 (d17790 v h) (neg2 b93) (neg2 b86) (neg2 b102) b283 b331 (neg2 b78) b18
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b334 : v 334 := u16x0 (d17821 v h) (neg2 b93) (neg2 b136) (neg2 b86) b283 b331 (neg2 b78) b243 b508 b576 b21 b507 b575 b18 (neg2 b2) (neg2 b9)
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b286 : ¬ v 286 := u3x0 h.g15.c1377 (neg2 b104) b50
  have b83 : ¬ v 83 := u3x1 h.g8.c759 (neg2 b136) b50
  have b281 : ¬ v 281 := u7x2 (d10018 v h) (neg2 b86) b18 b286 b283 b282 b285
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b347 : ¬ v 347 := u7x3 (d10097 v h) b21 (neg2 b86) b352 b349 b351 b348
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  exact u6x6 (d10206 v h) b21 (neg2 b299) b576 b578 b575 (neg2 b93)

theorem d17823 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 243 ∨ v 6 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b444 : v 444 := u8x0 (d17812 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u11x0 (d17819 v h) b6 (neg2 b27) b60 b79 b21 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b86 : ¬ v 86 := u16x0 (d17822 v h) (neg2 b78) b214 b243 b6 b63 b60 b576 b548 b79 b21 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b33 : v 33 := u9x7 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 (neg2 b93)
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b281 : v 281 := u8x0 (d14895 v h) (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17824 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 6 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b444 : v 444 := u8x0 (d17812 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u11x0 (d17819 v h) b6 (neg2 b27) b60 b79 b21 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b78 : ¬ v 78 := u10x0 (d17823 v h) b243 b6 (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b299 : ¬ v 299 := u5x3 (d17589 v h) (neg2 b347) (neg2 b68) b21 (neg2 b444)
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d17825 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ v 5 ∨ v 183 ∨ v 178 ∨ v 6 ∨ v 79 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b182 : v 182 := u6x4 (d9836 v h) b79 (neg2 b72) b184 b183 b6
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d17828 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 100 ∨ v 331 ∨ ¬ v 136 ∨ ¬ v 243 ∨ ¬ v 444 ∨ v 21 ∨ v 18 ∨ ¬ v 2 ∨ v 69 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b285 : v 285 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b304 : ¬ v 304 := u3x0 h.g17.c1509 (neg2 b100) b21
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b34 : v 34 := u3x2 h.g15.c1369 (neg2 b285) (neg2 b95)
  have b45 : v 45 := u3x2 h.g13.c1186 (neg2 b243) (neg2 b96)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b82 : ¬ v 82 := u3x1 h.g8.c758 (neg2 b136) b42
  have b333 : ¬ v 333 := u3x0 h.g19.c1742 (neg2 b96) b42
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b329 : ¬ v 329 := u7x4 (d10074 v h) (neg2 b86) b18 b334 b331 b333 b330
  have b299 : ¬ v 299 := u7x2 (d10040 v h) b21 (neg2 b86) b301 b300 b303 b304
  have b349 : v 349 := u12x8 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b507 b348 b300
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b83 : v 83 := u2x1 h.g21.c1856 (neg2 b349)
  have b375 : ¬ v 375 := u5x4 (d10499 v h) b414 b411 (neg2 b68) (neg2 b136)
  have b413 : v 413 := u3x2 (d8262 v h) (neg2 b78) b414
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b50 : v 50 := u3x2 h.g8.c759 (neg2 b136) (neg2 b83)
  have b49 : v 49 := u3x2 h.g7.c621 (neg2 b68) (neg2 b83)
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b33 : ¬ v 33 := u4x0 h.g6.c533 (neg2 b34) (neg2 b49) (neg2 b50)
  exact u10x10 (d15401 v h) b21 b548 (neg2 b374) b614 (neg2 b347) (neg2 b281) (neg2 b444) b33 b18 b69

theorem d17829 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 283 ∨ v 331 ∨ ¬ v 136 ∨ ¬ v 243 ∨ ¬ v 444 ∨ v 21 ∨ v 18 ∨ ¬ v 2 ∨ v 69 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b285 : ¬ v 285 := u11x0 (d17828 v h) (neg2 b100) b331 (neg2 b136) (neg2 b243) (neg2 b444) b21 b18 (neg2 b2) b69 (neg2 b9)
  have b333 : v 333 := u9x2 (d17769 v h) (neg2 b86) b285 b334 b286 b283 b331 (neg2 b78) b18
  have b281 : ¬ v 281 := u7x2 (d10018 v h) (neg2 b86) b18 b286 b283 b282 b285
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  have b34 : v 34 := u3x2 h.g19.c1741 (neg2 b333) (neg2 b95)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b53 : v 53 := u3x2 h.g13.c1187 (neg2 b243) (neg2 b97)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b83 : ¬ v 83 := u3x1 h.g8.c759 (neg2 b136) b50
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b347 : ¬ v 347 := u7x3 (d10097 v h) b21 (neg2 b86) b352 b349 b351 b348
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d17830 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 12 ∨ ¬ v 5 ∨ v 199 ∨ v 198 ∨ v 79 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b45)
  have b197 : v 197 := u6x4 (d9848 v h) b79 (neg2 b76) b198 b199 b43
  exact u2x2 h.g11.c981 (neg2 b197) b46

theorem d17831 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 18 ∨ ¬ v 2 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b444 : v 444 := u8x0 (d17812 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b29 : ¬ v 29 := u11x0 (d17819 v h) b6 (neg2 b27) b60 b79 b21 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b243 : v 243 := u9x0 (d17824 v h) b6 (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b100 : ¬ v 100 := u11x0 (d17829 v h) b283 b331 (neg2 b136) (neg2 b243) (neg2 b444) b21 b18 (neg2 b2) b69 (neg2 b9)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b5 : v 5 := u8x1 (d17825 v h) b100 b183 b178 b6 b79 (neg2 b10) (neg2 b9)
  have b182 : v 182 := u6x4 (d9836 v h) b79 (neg2 b72) b184 b183 b6
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b53 : ¬ v 53 := u8x0 (d17786 v h) (neg2 b5) (neg2 b12) b203 b79 b204 (neg2 b10) (neg2 b9)
  have b97 : ¬ v 97 := u3x1 h.g13.c1187 (neg2 b243) b53
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b45 : ¬ v 45 := u8x0 (d17830 v h) (neg2 b12) (neg2 b5) b199 b198 b79 (neg2 b10) (neg2 b9)
  have b96 : ¬ v 96 := u3x1 h.g13.c1186 (neg2 b243) b45
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b101 : ¬ v 101 := u9x0 (d17773 v h) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18
  have b7 : v 7 := u7x3 (d17720 v h) b101 b94 b8 (neg2 b58) (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b347 : v 347 := u8x0 (d13611 v h) (neg2 b377) b63 b35 b34 (neg2 b2) (neg2 b5) (neg2 b376)
  have b299 : ¬ v 299 := u6x4 (d4225 v h) b21 (neg2 b86) b548 (neg2 b347) b547
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  exact u9x9 (d16060 v h) b63 (neg2 b5) (neg2 b2) b35 b521 b34 b517 (neg2 b377) (neg2 b376)

theorem d17832 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ v 304 ∨ v 358 ∨ v 355 ∨ v 53 ∨ ¬ v 136 ∨ ¬ v 11 ∨ ¬ v 86 ∨ v 508 ∨ v 548 ∨ v 21 ∨ v 547 ∨ v 507 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b433 : v 433 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b305 : ¬ v 305 := u2x1 h.g25.c2247 (neg2 b433)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b82 : ¬ v 82 := u3x1 h.g8.c758 (neg2 b136) b42
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b347 : ¬ v 347 := u3x1 h.g32.c2781 (neg2 b550) b21
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b303 : ¬ v 303 := u3x0 h.g17.c1505 (neg2 b97) b53
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u7x7 (d10040 v h) b21 (neg2 b86) (neg2 b299) b301 b300 b303 b304

theorem d17833 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 78 ∨ v 243 ∨ ¬ v 6 ∨ ¬ v 444 ∨ v 21 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b53 : ¬ v 53 := u8x0 (d17798 v h) (neg2 b11) b203 (neg2 b6) b79 b204 (neg2 b10) (neg2 b9)
  have b45 : ¬ v 45 := u8x0 (d17799 v h) (neg2 b11) b198 (neg2 b6) b79 b199 (neg2 b10) (neg2 b9)
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b433 : ¬ v 433 := u14x0 (d17832 v h) b304 b358 b355 b53 (neg2 b136) (neg2 b11) (neg2 b86) b508 b548 b21 b547 b507 (neg2 b2)
  have b434 : v 434 := u5x3 (d9916 v h) b60 (neg2 b380) b12 b433
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  have b54 : v 54 := u2x1 h.g25.c2251 (neg2 b434)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b50 : ¬ v 50 := u4x2 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b54)
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  have b83 : ¬ v 83 := u3x1 h.g8.c759 (neg2 b136) b50
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b96 : v 96 := u5x0 (d10042 v h) b310 (neg2 b305) b307 b306
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b351 : ¬ v 351 := u3x0 h.g21.c1877 (neg2 b96) b45
  exact u7x7 (d10097 v h) b21 (neg2 b86) b352 (neg2 b347) b349 b351 b348

theorem d17834 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 3 ∨ v 243 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 377 ∨ v 59 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b49 : ¬ v 49 := u4x2 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b53)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : ¬ v 275 := u4x1 (d10469 v h) b49 (neg2 b104) b620
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d17835 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 334 ∨ ¬ v 93 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 243 ∨ v 508 ∨ v 576 ∨ v 21 ∨ ¬ v 68 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : ¬ v 136 := u16x2 (d17821 v h) b334 (neg2 b93) (neg2 b86) b283 b331 (neg2 b78) b243 b508 b576 b21 b507 b575 b18 (neg2 b2) (neg2 b9)
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d17836 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 279 ∨ v 327 ∨ v 328 ∨ v 25 ∨ v 1 ∨ v 243 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : v 217 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b280 : v 280 := u8x3 (d17730 v h) (neg2 b87) b327 b279 b25 b328 b1 (neg2 b58)
  have b323 : ¬ v 323 := u7x6 (d10067 v h) (neg2 b87) b25 b328 b325 b324 b327
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  have b46 : ¬ v 46 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b45)
  exact u2x2 h.g24.c2122 (neg2 b401) b46

theorem d17837 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 243 ∨ ¬ v 6 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b444 : v 444 := u8x0 (d17812 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b93 : v 93 := u11x0 (d17833 v h) (neg2 b78) b243 (neg2 b6) (neg2 b444) b21 (neg2 b68) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b104 : ¬ v 104 := u9x0 (d17834 v h) (neg2 b3) b243 b5 (neg2 b6) (neg2 b61) (neg2 b377) b59 (neg2 b10)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b86 : ¬ v 86 := u14x0 (d17835 v h) b334 (neg2 b93) b283 b331 (neg2 b78) b243 b508 b576 b21 (neg2 b68) b18 (neg2 b2) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b217 : ¬ v 217 := u11x0 (d17836 v h) b279 b327 b328 b25 b1 b243 (neg2 b58) b59 (neg2 b10) (neg2 b9)
  have b8 : v 8 := u6x4 (d9861 v h) (neg2 b78) (neg2 b72) b218 b219 b217
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b614 : v 614 := u9x0 (d12207 v h) b373 (neg2 b378) b7 b37 b33 b612 b508 (neg2 b102)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b509 : ¬ v 509 := u12x4 (d12435 v h) b33 (neg2 b39) b59 (neg2 b444) (neg2 b614) b123 b373 (neg2 b36) (neg2 b20) b124 (neg2 b75)
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d17838 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 6 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b444 : v 444 := u8x0 (d17812 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b78 : ¬ v 78 := u10x0 (d17837 v h) b243 (neg2 b6) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b299 : ¬ v 299 := u5x3 (d17589 v h) (neg2 b347) (neg2 b68) b21 (neg2 b444)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d17839 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ v 34 ∨ ¬ v 86 ∨ v 508 ∨ v 548 ∨ v 21 ∨ v 547 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b433 : v 433 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b305 : ¬ v 305 := u2x1 h.g25.c2247 (neg2 b433)
  have b281 : v 281 := u2x1 h.g25.c2246 (neg2 b433)
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  have b347 : ¬ v 347 := u3x1 h.g32.c2781 (neg2 b550) b21
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d17840 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 12 ∨ ¬ v 86 ∨ v 508 ∨ v 60 ∨ v 576 ∨ v 548 ∨ v 21 ∨ ¬ v 68 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : v 434 := u5x3 (d9916 v h) b60 (neg2 b380) b12 b433
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b299 : ¬ v 299 := u7x0 (d16503 v h) b578 b550 b576 b548 b21 (neg2 b68)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

end Cached8101.AsymSevenEight
