import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup29

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d17078 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 235 ∨ v 371 ∨ v 369 ∨ ¬ v 80 ∨ v 370 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b372 : v 372 := u5x4 h.g55.c7356 (neg2 b80) b369 b370 b371
  exact u3x3 h.g54.c7351 (neg2 b372) (neg2 b235) b27

theorem d17079 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 28 ∨ v 371 ∨ v 369 ∨ ¬ v 80 ∨ v 370 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b372 : v 372 := u5x4 h.g55.c7356 (neg2 b80) b369 b370 b371
  exact u3x3 h.g54.c7352 (neg2 b372) (neg2 b240) b28

theorem d17080 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 30 ∨ v 371 ∨ v 369 ∨ ¬ v 80 ∨ v 370 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b372 : v 372 := u5x4 h.g55.c7356 (neg2 b80) b369 b370 b371
  exact u3x3 h.g54.c7354 (neg2 b372) (neg2 b248) b30

theorem d17081 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 29 ∨ v 371 ∨ v 369 ∨ ¬ v 80 ∨ v 370 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b372 : v 372 := u5x4 h.g55.c7356 (neg2 b80) b369 b370 b371
  exact u3x3 h.g54.c7353 (neg2 b372) (neg2 b244) b29

theorem d17082 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 230 ∨ v 371 ∨ v 369 ∨ ¬ v 80 ∨ v 370 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b372 : v 372 := u5x4 h.g55.c7356 (neg2 b80) b369 b370 b371
  exact u3x3 h.g54.c7350 (neg2 b372) (neg2 b230) b26

theorem d17083 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ ¬ v 84 ∨ v 374 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  exact u2x2 h.g55.c7373 (neg2 b375) b256

theorem d17084 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 34 ∨ ¬ v 84 ∨ v 374 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  exact u3x3 h.g55.c7375 (neg2 b375) (neg2 b230) b34

theorem d17085 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 37 ∨ ¬ v 84 ∨ v 374 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  exact u3x3 h.g55.c7378 (neg2 b375) (neg2 b244) b37

theorem d17086 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 36 ∨ ¬ v 84 ∨ v 374 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  exact u3x3 h.g55.c7377 (neg2 b375) (neg2 b240) b36

theorem d17087 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 235 ∨ ¬ v 84 ∨ v 374 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  exact u3x3 h.g55.c7376 (neg2 b375) (neg2 b235) b35

theorem d17088 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 39 ∨ ¬ v 84 ∨ v 374 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  exact u3x3 h.g55.c7380 (neg2 b375) (neg2 b252) b39

theorem d17090 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ ¬ v 88 ∨ v 376 ∨ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  exact u2x2 h.g55.c7398 (neg2 b378) b256

theorem d17091 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 47 ∨ ¬ v 88 ∨ v 376 ∨ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  exact u3x3 h.g55.c7405 (neg2 b378) (neg2 b252) b47

theorem d17093 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 235 ∨ ¬ v 88 ∨ v 376 ∨ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  exact u3x3 h.g55.c7401 (neg2 b378) (neg2 b235) b43

theorem d17094 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 45 ∨ ¬ v 88 ∨ v 376 ∨ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  exact u3x3 h.g55.c7403 (neg2 b378) (neg2 b244) b45

theorem d17095 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 46 ∨ ¬ v 88 ∨ v 376 ∨ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  exact u3x3 h.g55.c7404 (neg2 b378) (neg2 b248) b46

theorem d17096 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 230 ∨ ¬ v 88 ∨ v 376 ∨ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  exact u3x3 h.g55.c7400 (neg2 b378) (neg2 b230) b42

theorem d17097 (v : Nat → Prop) (h : Inputs v) : v 256 ∨ v 380 ∨ ¬ v 92 ∨ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : ¬ v 256 := fun z => rejected (Or.inl z)
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  exact u2x2 h.g55.c7423 (neg2 b381) b256

theorem d17099 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 51 ∨ v 380 ∨ ¬ v 92 ∨ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  exact u3x3 h.g55.c7426 (neg2 b381) (neg2 b235) b51

theorem d17100 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 244 ∨ v 380 ∨ ¬ v 92 ∨ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  exact u3x3 h.g55.c7428 (neg2 b381) (neg2 b244) b53

theorem d17101 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 52 ∨ v 380 ∨ ¬ v 92 ∨ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  exact u3x3 h.g55.c7427 (neg2 b381) (neg2 b240) b52

theorem d17104 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 116 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr z))
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d17105 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 116 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr z))
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  exact u2x2 (d12928 v h) b3 (neg2 b114)

theorem d17107 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 115 ∨ ¬ v 74 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  exact u3x3 (d16324 v h) b116 b114 b115

theorem d17108 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 115 ∨ v 41 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  exact u3x3 (d16324 v h) b116 b114 b115

theorem d17109 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 115 ∨ ¬ v 90 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b114 : ¬ v 114 := u3x0 h.g23.c3207 (neg2 b90) b49
  exact u3x3 (d16324 v h) b116 b114 b115

theorem d17110 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 115 ∨ ¬ v 94 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  exact u3x3 (d16324 v h) b116 b114 b115

theorem d17111 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 115 ∨ v 25 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  exact u3x3 (d16324 v h) b116 b114 b115

theorem d17113 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 127 ∨ v 124 ∨ v 125 ∨ v 126 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  exact u2x2 h.g23.c3259 (neg2 b123) b81

theorem d17115 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 69 ∨ ¬ v 127 ∨ v 124 ∨ v 125 ∨ v 126 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  exact u3x3 h.g23.c3261 (neg2 b123) (neg2 b69) b6

theorem d17116 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 27 ∨ ¬ v 127 ∨ v 124 ∨ v 125 ∨ v 126 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  exact u3x3 h.g23.c3263 (neg2 b123) (neg2 b77) b27

theorem d17117 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 73 ∨ ¬ v 127 ∨ v 124 ∨ v 125 ∨ v 126 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  exact u3x3 h.g23.c3262 (neg2 b123) (neg2 b73) b19

theorem d17118 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 43 ∨ ¬ v 127 ∨ v 124 ∨ v 125 ∨ v 126 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  exact u3x3 h.g23.c3264 (neg2 b123) (neg2 b85) b43

theorem d17120 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 131 ∨ v 130 ∨ v 129 ∨ ¬ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b128 : v 128 := u5x1 h.g24.c3324 (neg2 b132) b129 b130 b131
  exact u2x2 h.g24.c3292 (neg2 b128) b81

theorem d17123 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 28 ∨ v 131 ∨ v 130 ∨ v 129 ∨ ¬ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b128 : v 128 := u5x1 h.g24.c3324 (neg2 b132) b129 b130 b131
  exact u3x3 h.g24.c3296 (neg2 b128) (neg2 b77) b28

theorem d17125 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 73 ∨ v 131 ∨ v 130 ∨ v 129 ∨ ¬ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b128 : v 128 := u5x1 h.g24.c3324 (neg2 b132) b129 b130 b131
  exact u3x3 h.g24.c3295 (neg2 b128) (neg2 b73) b20

theorem d17126 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 69 ∨ v 131 ∨ v 130 ∨ v 129 ∨ ¬ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b128 : v 128 := u5x1 h.g24.c3324 (neg2 b132) b129 b130 b131
  exact u3x3 h.g24.c3294 (neg2 b128) (neg2 b69) b8

theorem d17128 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 136 ∨ v 135 ∨ v 134 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b133 : v 133 := u4x1 h.g24.c3349 (neg2 b136) b134 b135
  exact u2x2 h.g24.c3325 (neg2 b133) b82

theorem d17129 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 70 ∨ ¬ v 136 ∨ v 135 ∨ v 134 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b133 : v 133 := u4x1 h.g24.c3349 (neg2 b136) b134 b135
  exact u3x3 h.g24.c3327 (neg2 b133) (neg2 b70) b10

theorem d17134 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 86 ∨ ¬ v 136 ∨ v 135 ∨ v 134 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b133 : v 133 := u4x1 h.g24.c3349 (neg2 b136) b134 b135
  exact u3x3 h.g24.c3330 (neg2 b133) (neg2 b86) b45

theorem d17135 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 78 ∨ ¬ v 136 ∨ v 135 ∨ v 134 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b133 : v 133 := u4x1 h.g24.c3349 (neg2 b136) b134 b135
  exact u3x3 h.g24.c3329 (neg2 b133) (neg2 b78) b29

theorem d17136 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 140 ∨ v 139 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b137 : v 137 := u4x1 h.g24.c3374 (neg2 b140) b138 b139
  exact u2x2 h.g24.c3350 (neg2 b137) b81

theorem d17139 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 69 ∨ ¬ v 140 ∨ v 139 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b137 : v 137 := u4x1 h.g24.c3374 (neg2 b140) b138 b139
  exact u3x3 h.g24.c3352 (neg2 b137) (neg2 b69) b12

theorem d17141 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 22 ∨ ¬ v 140 ∨ v 139 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b137 : v 137 := u4x1 h.g24.c3374 (neg2 b140) b138 b139
  exact u3x3 h.g24.c3353 (neg2 b137) (neg2 b73) b22

theorem d17144 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 144 ∨ v 142 ∨ v 143 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  exact u2x2 h.g24.c3375 (neg2 b141) b81

theorem d17147 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 31 ∨ ¬ v 144 ∨ v 142 ∨ v 143 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  exact u3x3 h.g25.c3379 (neg2 b141) (neg2 b77) b31

theorem d17149 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 73 ∨ ¬ v 144 ∨ v 142 ∨ v 143 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  exact u3x3 h.g25.c3378 (neg2 b141) (neg2 b73) b23

theorem d17152 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 148 ∨ v 147 ∨ v 146 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b145 : v 145 := u4x1 h.g25.c3424 (neg2 b148) b146 b147
  exact u2x2 h.g25.c3400 (neg2 b145) b81

theorem d17154 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 73 ∨ ¬ v 148 ∨ v 147 ∨ v 146 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b145 : v 145 := u4x1 h.g25.c3424 (neg2 b148) b146 b147
  exact u3x3 h.g25.c3403 (neg2 b145) (neg2 b73) b24

theorem d17156 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 69 ∨ ¬ v 148 ∨ v 147 ∨ v 146 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b145 : v 145 := u4x1 h.g25.c3424 (neg2 b148) b146 b147
  exact u3x3 h.g25.c3402 (neg2 b145) (neg2 b69) b16

theorem d17158 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 32 ∨ ¬ v 148 ∨ v 147 ∨ v 146 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b145 : v 145 := u4x1 h.g25.c3424 (neg2 b148) b146 b147
  exact u3x3 h.g25.c3404 (neg2 b145) (neg2 b77) b32

theorem d17160 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 153 ∨ v 152 ∨ v 151 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b150 : v 150 := u4x2 (d16319 v h) (neg2 b153) b152 b151
  exact u2x2 h.g25.c3433 (neg2 b150) b86

theorem d17162 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 153 ∨ v 152 ∨ v 151 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b150 : v 150 := u4x2 (d16319 v h) (neg2 b153) b152 b151
  exact u2x2 (d12945 v h) (neg2 b66) (neg2 b150)

theorem d17163 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 17 ∨ ¬ v 153 ∨ v 152 ∨ v 151 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b150 : v 150 := u4x2 (d16319 v h) (neg2 b153) b152 b151
  exact u3x3 h.g25.c3436 (neg2 b150) (neg2 b74) b17

theorem d17164 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 78 ∨ ¬ v 153 ∨ v 152 ∨ v 151 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b150 : v 150 := u4x2 (d16319 v h) (neg2 b153) b152 b151
  exact u3x3 h.g25.c3437 (neg2 b150) (neg2 b78) b25

theorem d17166 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 57 ∨ ¬ v 153 ∨ v 152 ∨ v 151 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b150 : v 150 := u4x2 (d16319 v h) (neg2 b153) b152 b151
  exact u3x3 h.g25.c3440 (neg2 b150) (neg2 b94) b57

theorem d17167 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 82 ∨ ¬ v 153 ∨ v 152 ∨ v 151 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b150 : v 150 := u4x2 (d16319 v h) (neg2 b153) b152 b151
  exact u3x3 h.g25.c3438 (neg2 b150) (neg2 b82) b33

theorem d17168 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 163 ∨ v 161 ∨ v 162 ∨ v 160 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  exact u2x2 (d7947 v h) (neg2 b159) b5

theorem d17169 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 163 ∨ v 161 ∨ v 162 ∨ v 160 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  exact u2x2 h.g26.c3491 (neg2 b159) b85

theorem d17171 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 69 ∨ ¬ v 163 ∨ v 161 ∨ v 162 ∨ v 160 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  exact u3x3 h.g26.c3493 (neg2 b159) (neg2 b69) b6

theorem d17172 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 27 ∨ ¬ v 163 ∨ v 161 ∨ v 162 ∨ v 160 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  exact u3x3 h.g26.c3495 (neg2 b159) (neg2 b77) b27

theorem d17173 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 73 ∨ ¬ v 163 ∨ v 161 ∨ v 162 ∨ v 160 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  exact u3x3 h.g26.c3494 (neg2 b159) (neg2 b73) b19

theorem d17174 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 35 ∨ ¬ v 163 ∨ v 161 ∨ v 162 ∨ v 160 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  exact u3x3 h.g26.c3496 (neg2 b159) (neg2 b81) b35

theorem d17176 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 168 ∨ v 167 ∨ v 165 ∨ v 166 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b164 : v 164 := u5x1 h.g26.c3556 (neg2 b168) b165 b166 b167
  exact u2x2 h.g26.c3524 (neg2 b164) b85

theorem d17177 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 168 ∨ v 167 ∨ v 165 ∨ v 166 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b164 : v 164 := u5x1 h.g26.c3556 (neg2 b168) b165 b166 b167
  exact u2x2 (d7948 v h) (neg2 b164) b7

theorem d17178 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 28 ∨ ¬ v 168 ∨ v 167 ∨ v 165 ∨ v 166 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b164 : v 164 := u5x1 h.g26.c3556 (neg2 b168) b165 b166 b167
  exact u3x3 h.g26.c3528 (neg2 b164) (neg2 b77) b28

theorem d17180 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 73 ∨ ¬ v 168 ∨ v 167 ∨ v 165 ∨ v 166 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b164 : v 164 := u5x1 h.g26.c3556 (neg2 b168) b165 b166 b167
  exact u3x3 h.g26.c3527 (neg2 b164) (neg2 b73) b20

theorem d17181 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 69 ∨ ¬ v 168 ∨ v 167 ∨ v 165 ∨ v 166 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b164 : v 164 := u5x1 h.g26.c3556 (neg2 b168) b165 b166 b167
  exact u3x3 h.g26.c3526 (neg2 b164) (neg2 b69) b8

theorem d17184 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 171 ∨ ¬ v 172 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b169 : v 169 := u4x1 h.g27.c3581 (neg2 b172) b170 b171
  exact u2x2 h.g26.c3557 (neg2 b169) b86

theorem d17185 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 70 ∨ v 171 ∨ ¬ v 172 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b169 : v 169 := u4x1 h.g27.c3581 (neg2 b172) b170 b171
  exact u3x3 h.g26.c3559 (neg2 b169) (neg2 b70) b10

theorem d17186 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 9 ∨ v 171 ∨ ¬ v 172 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b169 : v 169 := u4x1 h.g27.c3581 (neg2 b172) b170 b171
  exact u3x3 h.g26.c3558 (neg2 b169) (neg2 b66) b9

theorem d17189 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 37 ∨ v 171 ∨ ¬ v 172 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b169 : v 169 := u4x1 h.g27.c3581 (neg2 b172) b170 b171
  exact u3x3 h.g26.c3562 (neg2 b169) (neg2 b82) b37

theorem d17190 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 21 ∨ v 171 ∨ ¬ v 172 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b169 : v 169 := u4x1 h.g27.c3581 (neg2 b172) b170 b171
  exact u3x3 h.g26.c3560 (neg2 b169) (neg2 b74) b21

theorem d17191 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 78 ∨ v 171 ∨ ¬ v 172 ∨ v 170 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b169 : v 169 := u4x1 h.g27.c3581 (neg2 b172) b170 b171
  exact u3x3 h.g26.c3561 (neg2 b169) (neg2 b78) b29

theorem d17192 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 176 ∨ v 175 ∨ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b173 : v 173 := u4x1 h.g27.c3606 (neg2 b176) b174 b175
  exact u2x2 h.g27.c3582 (neg2 b173) b85

theorem d17195 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 69 ∨ ¬ v 176 ∨ v 175 ∨ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b173 : v 173 := u4x1 h.g27.c3606 (neg2 b176) b174 b175
  exact u3x3 h.g27.c3584 (neg2 b173) (neg2 b69) b12

theorem d17197 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 22 ∨ ¬ v 176 ∨ v 175 ∨ v 174 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b173 : v 173 := u4x1 h.g27.c3606 (neg2 b176) b174 b175
  exact u3x3 h.g27.c3585 (neg2 b173) (neg2 b73) b22

theorem d17200 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 180 ∨ v 178 ∨ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b177 : v 177 := u4x1 h.g27.c3631 (neg2 b180) b178 b179
  exact u2x2 h.g27.c3607 (neg2 b177) b85

theorem d17201 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 180 ∨ v 178 ∨ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b177 : v 177 := u4x1 h.g27.c3631 (neg2 b180) b178 b179
  exact u2x2 (d7950 v h) (neg2 b177) b13

theorem d17203 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 31 ∨ ¬ v 180 ∨ v 178 ∨ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b177 : v 177 := u4x1 h.g27.c3631 (neg2 b180) b178 b179
  exact u3x3 h.g27.c3611 (neg2 b177) (neg2 b77) b31

theorem d17204 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 14 ∨ ¬ v 180 ∨ v 178 ∨ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b177 : v 177 := u4x1 h.g27.c3631 (neg2 b180) b178 b179
  exact u3x3 h.g27.c3609 (neg2 b177) (neg2 b69) b14

theorem d17205 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 73 ∨ ¬ v 180 ∨ v 178 ∨ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b177 : v 177 := u4x1 h.g27.c3631 (neg2 b180) b178 b179
  exact u3x3 h.g27.c3610 (neg2 b177) (neg2 b73) b23

theorem d17208 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 184 ∨ v 182 ∨ v 183 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b181 : v 181 := u4x1 h.g28.c3656 (neg2 b184) b182 b183
  exact u2x2 h.g27.c3632 (neg2 b181) b85

theorem d17209 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 184 ∨ v 182 ∨ v 183 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b181 : v 181 := u4x1 h.g28.c3656 (neg2 b184) b182 b183
  exact u2x2 (d7951 v h) (neg2 b181) b15

theorem d17211 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 73 ∨ ¬ v 184 ∨ v 182 ∨ v 183 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b181 : v 181 := u4x1 h.g28.c3656 (neg2 b184) b182 b183
  exact u3x3 h.g27.c3635 (neg2 b181) (neg2 b73) b24

theorem d17212 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 69 ∨ ¬ v 184 ∨ v 182 ∨ v 183 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b181 : v 181 := u4x1 h.g28.c3656 (neg2 b184) b182 b183
  exact u3x3 h.g27.c3634 (neg2 b181) (neg2 b69) b16

theorem d17214 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 32 ∨ ¬ v 184 ∨ v 182 ∨ v 183 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b181 : v 181 := u4x1 h.g28.c3656 (neg2 b184) b182 b183
  exact u3x3 h.g27.c3636 (neg2 b181) (neg2 b77) b32

theorem d17216 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 188 ∨ v 187 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b186 : v 186 := u4x2 (d16337 v h) (neg2 b189) b188 b187
  exact u2x2 h.g28.c3665 (neg2 b186) b90

theorem d17217 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 188 ∨ v 187 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b186 : v 186 := u4x2 (d16337 v h) (neg2 b189) b188 b187
  exact u2x2 (d12927 v h) b3 (neg2 b186)

theorem d17218 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 188 ∨ v 187 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b186 : v 186 := u4x2 (d16337 v h) (neg2 b189) b188 b187
  exact u2x2 (d12948 v h) (neg2 b66) (neg2 b186)

theorem d17219 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 17 ∨ v 188 ∨ v 187 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b186 : v 186 := u4x2 (d16337 v h) (neg2 b189) b188 b187
  exact u3x3 h.g28.c3668 (neg2 b186) (neg2 b74) b17

theorem d17220 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 86 ∨ v 188 ∨ v 187 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b186 : v 186 := u4x2 (d16337 v h) (neg2 b189) b188 b187
  exact u3x3 h.g28.c3671 (neg2 b186) (neg2 b86) b41

theorem d17221 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 82 ∨ v 188 ∨ v 187 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b186 : v 186 := u4x2 (d16337 v h) (neg2 b189) b188 b187
  exact u3x3 h.g28.c3670 (neg2 b186) (neg2 b82) b33

theorem d17222 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 57 ∨ v 188 ∨ v 187 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b186 : v 186 := u4x2 (d16337 v h) (neg2 b189) b188 b187
  exact u3x3 h.g28.c3672 (neg2 b186) (neg2 b94) b57

theorem d17223 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 78 ∨ v 188 ∨ v 187 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b186 : v 186 := u4x2 (d16337 v h) (neg2 b189) b188 b187
  exact u3x3 h.g28.c3669 (neg2 b186) (neg2 b78) b25

theorem d17224 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 196 ∨ ¬ v 199 ∨ v 198 ∨ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u2x2 (d7954 v h) (neg2 b195) b5

theorem d17225 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 196 ∨ ¬ v 199 ∨ v 198 ∨ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u2x2 h.g28.c3723 (neg2 b195) b89

theorem d17227 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 69 ∨ v 196 ∨ ¬ v 199 ∨ v 198 ∨ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u3x3 h.g28.c3725 (neg2 b195) (neg2 b69) b6

theorem d17228 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 27 ∨ v 196 ∨ ¬ v 199 ∨ v 198 ∨ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u3x3 h.g28.c3727 (neg2 b195) (neg2 b77) b27

theorem d17229 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 73 ∨ v 196 ∨ ¬ v 199 ∨ v 198 ∨ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u3x3 h.g28.c3726 (neg2 b195) (neg2 b73) b19

theorem d17231 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 43 ∨ v 196 ∨ ¬ v 199 ∨ v 198 ∨ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u3x3 h.g28.c3729 (neg2 b195) (neg2 b85) b43

theorem d17232 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 203 ∨ v 201 ∨ ¬ v 204 ∨ v 202 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b200 : v 200 := u5x1 h.g29.c3788 (neg2 b204) b201 b202 b203
  exact u2x2 h.g29.c3756 (neg2 b200) b89

theorem d17233 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 203 ∨ v 201 ∨ ¬ v 204 ∨ v 202 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b200 : v 200 := u5x1 h.g29.c3788 (neg2 b204) b201 b202 b203
  exact u2x2 (d7955 v h) (neg2 b200) b7

theorem d17235 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 28 ∨ v 203 ∨ v 201 ∨ ¬ v 204 ∨ v 202 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b200 : v 200 := u5x1 h.g29.c3788 (neg2 b204) b201 b202 b203
  exact u3x3 h.g29.c3760 (neg2 b200) (neg2 b77) b28

theorem d17236 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 73 ∨ v 203 ∨ v 201 ∨ ¬ v 204 ∨ v 202 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b200 : v 200 := u5x1 h.g29.c3788 (neg2 b204) b201 b202 b203
  exact u3x3 h.g29.c3759 (neg2 b200) (neg2 b73) b20

theorem d17237 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 69 ∨ v 203 ∨ v 201 ∨ ¬ v 204 ∨ v 202 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b200 : v 200 := u5x1 h.g29.c3788 (neg2 b204) b201 b202 b203
  exact u3x3 h.g29.c3758 (neg2 b200) (neg2 b69) b8

theorem d17240 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  exact u2x2 h.g29.c3789 (neg2 b205) b90

theorem d17241 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 70 ∨ ¬ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  exact u3x3 h.g29.c3791 (neg2 b205) (neg2 b70) b10

theorem d17242 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 9 ∨ ¬ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  exact u3x3 h.g29.c3790 (neg2 b205) (neg2 b66) b9

theorem d17244 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 37 ∨ ¬ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  exact u3x3 h.g29.c3794 (neg2 b205) (neg2 b82) b37

theorem d17245 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 21 ∨ ¬ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  exact u3x3 h.g29.c3792 (neg2 b205) (neg2 b74) b21

theorem d17246 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 86 ∨ ¬ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  exact u3x3 h.g29.c3795 (neg2 b205) (neg2 b86) b45

theorem d17247 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 78 ∨ ¬ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  exact u3x3 h.g29.c3793 (neg2 b205) (neg2 b78) b29

theorem d17248 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 212 ∨ v 211 ∨ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b209 : v 209 := u4x1 h.g30.c3838 (neg2 b212) b210 b211
  exact u2x2 h.g29.c3814 (neg2 b209) b89

theorem d17249 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 212 ∨ v 211 ∨ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b209 : v 209 := u4x1 h.g30.c3838 (neg2 b212) b210 b211
  exact u2x2 (d7956 v h) (neg2 b209) b11

theorem d17251 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 69 ∨ ¬ v 212 ∨ v 211 ∨ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b209 : v 209 := u4x1 h.g30.c3838 (neg2 b212) b210 b211
  exact u3x3 h.g29.c3816 (neg2 b209) (neg2 b69) b12

theorem d17253 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 22 ∨ ¬ v 212 ∨ v 211 ∨ v 210 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b209 : v 209 := u4x1 h.g30.c3838 (neg2 b212) b210 b211
  exact u3x3 h.g29.c3817 (neg2 b209) (neg2 b73) b22

theorem d17256 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 216 ∨ v 214 ∨ v 215 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b213 : v 213 := u4x1 h.g30.c3863 (neg2 b216) b214 b215
  exact u2x2 h.g30.c3839 (neg2 b213) b89

theorem d17257 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 216 ∨ v 214 ∨ v 215 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b213 : v 213 := u4x1 h.g30.c3863 (neg2 b216) b214 b215
  exact u2x2 (d7957 v h) (neg2 b213) b13

theorem d17259 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 31 ∨ ¬ v 216 ∨ v 214 ∨ v 215 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b213 : v 213 := u4x1 h.g30.c3863 (neg2 b216) b214 b215
  exact u3x3 h.g30.c3843 (neg2 b213) (neg2 b77) b31

theorem d17260 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 14 ∨ ¬ v 216 ∨ v 214 ∨ v 215 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b213 : v 213 := u4x1 h.g30.c3863 (neg2 b216) b214 b215
  exact u3x3 h.g30.c3841 (neg2 b213) (neg2 b69) b14

theorem d17261 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 73 ∨ ¬ v 216 ∨ v 214 ∨ v 215 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b213 : v 213 := u4x1 h.g30.c3863 (neg2 b216) b214 b215
  exact u3x3 h.g30.c3842 (neg2 b213) (neg2 b73) b23

theorem d17262 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 47 ∨ ¬ v 216 ∨ v 214 ∨ v 215 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b213 : v 213 := u4x1 h.g30.c3863 (neg2 b216) b214 b215
  exact u3x3 h.g30.c3845 (neg2 b213) (neg2 b85) b47

theorem d17264 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 220 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b217 : v 217 := u4x1 h.g30.c3888 (neg2 b220) b218 b219
  exact u2x2 h.g30.c3864 (neg2 b217) b89

theorem d17265 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 220 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b217 : v 217 := u4x1 h.g30.c3888 (neg2 b220) b218 b219
  exact u2x2 (d7958 v h) (neg2 b217) b15

theorem d17267 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 73 ∨ ¬ v 220 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b217 : v 217 := u4x1 h.g30.c3888 (neg2 b220) b218 b219
  exact u3x3 h.g30.c3867 (neg2 b217) (neg2 b73) b24

theorem d17268 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 48 ∨ ¬ v 220 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b217 : v 217 := u4x1 h.g30.c3888 (neg2 b220) b218 b219
  exact u3x3 h.g30.c3870 (neg2 b217) (neg2 b85) b48

theorem d17269 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 69 ∨ ¬ v 220 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b217 : v 217 := u4x1 h.g30.c3888 (neg2 b220) b218 b219
  exact u3x3 h.g30.c3866 (neg2 b217) (neg2 b69) b16

theorem d17271 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 32 ∨ ¬ v 220 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b217 : v 217 := u4x1 h.g30.c3888 (neg2 b220) b218 b219
  exact u3x3 h.g30.c3868 (neg2 b217) (neg2 b77) b32

theorem d17272 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 235 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  exact u2x2 (d7961 v h) (neg2 b231) b5

theorem d17273 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 235 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  exact u2x2 h.g31.c3955 (neg2 b231) b93

theorem d17274 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 69 ∨ ¬ v 235 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  exact u3x3 h.g31.c3957 (neg2 b231) (neg2 b69) b6

theorem d17275 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 27 ∨ ¬ v 235 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  exact u3x3 h.g31.c3959 (neg2 b231) (neg2 b77) b27

theorem d17276 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 73 ∨ ¬ v 235 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  exact u3x3 h.g31.c3958 (neg2 b231) (neg2 b73) b19

theorem d17277 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 43 ∨ ¬ v 235 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  exact u3x3 h.g31.c3961 (neg2 b231) (neg2 b85) b43

theorem d17278 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 35 ∨ ¬ v 235 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  exact u3x3 h.g31.c3960 (neg2 b231) (neg2 b81) b35

theorem d17279 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 51 ∨ ¬ v 235 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b231 : v 231 := u4x1 (d12728 v h) (neg2 b235) b233 b234
  exact u3x3 h.g31.c3962 (neg2 b231) (neg2 b89) b51

theorem d17280 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 240 ∨ v 239 ∨ v 238 ∨ v 237 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b236 : v 236 := u5x1 h.g32.c4020 (neg2 b240) b237 b238 b239
  exact u2x2 h.g31.c3988 (neg2 b236) b93

theorem d17281 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 240 ∨ v 239 ∨ v 238 ∨ v 237 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b236 : v 236 := u5x1 h.g32.c4020 (neg2 b240) b237 b238 b239
  exact u2x2 (d7962 v h) (neg2 b236) b7

theorem d17283 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 28 ∨ ¬ v 240 ∨ v 239 ∨ v 238 ∨ v 237 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b236 : v 236 := u5x1 h.g32.c4020 (neg2 b240) b237 b238 b239
  exact u3x3 h.g31.c3992 (neg2 b236) (neg2 b77) b28

theorem d17285 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 73 ∨ ¬ v 240 ∨ v 239 ∨ v 238 ∨ v 237 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b236 : v 236 := u5x1 h.g32.c4020 (neg2 b240) b237 b238 b239
  exact u3x3 h.g31.c3991 (neg2 b236) (neg2 b73) b20

theorem d17286 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 69 ∨ ¬ v 240 ∨ v 239 ∨ v 238 ∨ v 237 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b236 : v 236 := u5x1 h.g32.c4020 (neg2 b240) b237 b238 b239
  exact u3x3 h.g31.c3990 (neg2 b236) (neg2 b69) b8

theorem d17288 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 244 ∨ v 243 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  exact u2x2 h.g32.c4021 (neg2 b241) b94

theorem d17289 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 70 ∨ ¬ v 244 ∨ v 243 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  exact u3x3 h.g32.c4023 (neg2 b241) (neg2 b70) b10

theorem d17290 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 9 ∨ ¬ v 244 ∨ v 243 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  exact u3x3 h.g32.c4022 (neg2 b241) (neg2 b66) b9

theorem d17293 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 21 ∨ ¬ v 244 ∨ v 243 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  exact u3x3 h.g32.c4024 (neg2 b241) (neg2 b74) b21

theorem d17294 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 86 ∨ ¬ v 244 ∨ v 243 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  exact u3x3 h.g32.c4027 (neg2 b241) (neg2 b86) b45

theorem d17295 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 78 ∨ ¬ v 244 ∨ v 243 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  exact u3x3 h.g32.c4025 (neg2 b241) (neg2 b78) b29

theorem d17296 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 248 ∨ v 246 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b245 : v 245 := u4x1 h.g32.c4070 (neg2 b248) b246 b247
  exact u2x2 (d7963 v h) (neg2 b245) b11

theorem d17297 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 248 ∨ v 246 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b245 : v 245 := u4x1 h.g32.c4070 (neg2 b248) b246 b247
  exact u2x2 h.g32.c4046 (neg2 b245) b93

theorem d17298 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 69 ∨ ¬ v 248 ∨ v 246 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b245 : v 245 := u4x1 h.g32.c4070 (neg2 b248) b246 b247
  exact u3x3 h.g32.c4048 (neg2 b245) (neg2 b69) b12

theorem d17299 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 30 ∨ ¬ v 248 ∨ v 246 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b245 : v 245 := u4x1 h.g32.c4070 (neg2 b248) b246 b247
  exact u3x3 h.g32.c4050 (neg2 b245) (neg2 b77) b30

theorem d17300 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 22 ∨ ¬ v 248 ∨ v 246 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b245 : v 245 := u4x1 h.g32.c4070 (neg2 b248) b246 b247
  exact u3x3 h.g32.c4049 (neg2 b245) (neg2 b73) b22

theorem d17304 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 252 ∨ v 251 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b249 : v 249 := u4x1 h.g33.c4095 (neg2 b252) b250 b251
  exact u2x2 h.g32.c4071 (neg2 b249) b93

theorem d17305 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 252 ∨ v 251 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b249 : v 249 := u4x1 h.g33.c4095 (neg2 b252) b250 b251
  exact u2x2 (d7964 v h) (neg2 b249) b13

theorem d17306 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 31 ∨ ¬ v 252 ∨ v 251 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b249 : v 249 := u4x1 h.g33.c4095 (neg2 b252) b250 b251
  exact u3x3 h.g32.c4075 (neg2 b249) (neg2 b77) b31

theorem d17307 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 14 ∨ ¬ v 252 ∨ v 251 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b249 : v 249 := u4x1 h.g33.c4095 (neg2 b252) b250 b251
  exact u3x3 h.g32.c4073 (neg2 b249) (neg2 b69) b14

theorem d17308 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 73 ∨ ¬ v 252 ∨ v 251 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b249 : v 249 := u4x1 h.g33.c4095 (neg2 b252) b250 b251
  exact u3x3 h.g32.c4074 (neg2 b249) (neg2 b73) b23

theorem d17309 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 47 ∨ ¬ v 252 ∨ v 251 ∨ v 250 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b249 : v 249 := u4x1 h.g33.c4095 (neg2 b252) b250 b251
  exact u3x3 h.g32.c4077 (neg2 b249) (neg2 b85) b47

theorem d17312 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 256 ∨ v 254 ∨ v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b253 : v 253 := u4x1 h.g33.c4120 (neg2 b256) b254 b255
  exact u2x2 h.g33.c4096 (neg2 b253) b93

theorem d17313 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 256 ∨ v 254 ∨ v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b253 : v 253 := u4x1 h.g33.c4120 (neg2 b256) b254 b255
  exact u2x2 (d7965 v h) (neg2 b253) b15

theorem d17315 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 73 ∨ ¬ v 256 ∨ v 254 ∨ v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b253 : v 253 := u4x1 h.g33.c4120 (neg2 b256) b254 b255
  exact u3x3 h.g33.c4099 (neg2 b253) (neg2 b73) b24

theorem d17316 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 48 ∨ ¬ v 256 ∨ v 254 ∨ v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b253 : v 253 := u4x1 h.g33.c4120 (neg2 b256) b254 b255
  exact u3x3 h.g33.c4102 (neg2 b253) (neg2 b85) b48

theorem d17317 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 69 ∨ ¬ v 256 ∨ v 254 ∨ v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b253 : v 253 := u4x1 h.g33.c4120 (neg2 b256) b254 b255
  exact u3x3 h.g33.c4098 (neg2 b253) (neg2 b69) b16

theorem d17318 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 32 ∨ ¬ v 256 ∨ v 254 ∨ v 255 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b253 : v 253 := u4x1 h.g33.c4120 (neg2 b256) b254 b255
  exact u3x3 h.g33.c4100 (neg2 b253) (neg2 b77) b32

theorem d17320 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ ¬ v 93 ∨ v 299 ∨ v 300 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  exact u2x2 h.g48.c6736 (neg2 b298) b136

theorem d17329 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 94 ∨ v 327 ∨ v 328 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  exact u2x2 (d8073 v h) (neg2 b326) b57

theorem d17336 (v : Nat → Prop) (h : Inputs v) : v 144 ∨ ¬ v 95 ∨ v 356 ∨ v 355 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : ¬ v 144 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  exact u2x2 h.g53.c7200 (neg2 b354) b144

theorem d17337 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 95 ∨ v 356 ∨ v 355 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  exact u2x2 (d8080 v h) (neg2 b354) b57

theorem d17341 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 122 ∨ ¬ v 95 ∨ v 356 ∨ v 355 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  exact u3x3 h.g53.c7202 (neg2 b354) (neg2 b122) b58

theorem d17344 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 96 ∨ v 384 ∨ v 383 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  exact u2x2 (d8087 v h) (neg2 b382) b57

theorem d17352 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 106 ∨ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr z))
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  exact u2x2 (d7934 v h) (neg2 b105) b5

theorem d17353 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 106 ∨ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr z))
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d17354 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 107 ∨ ¬ v 89 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b105 : ¬ v 105 := u3x0 h.g22.c3133 (neg2 b89) b51
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d17355 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 107 ∨ v 59 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b105 : ¬ v 105 := u3x0 h.g22.c3134 (neg2 b93) b59
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d17356 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 107 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d17357 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 107 ∨ ¬ v 77 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d17358 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 107 ∨ ¬ v 85 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b105 : ¬ v 105 := u3x0 h.g22.c3132 (neg2 b85) b43
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d17359 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 107 ∨ ¬ v 81 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b105 : ¬ v 105 := u3x0 h.g22.c3131 (neg2 b81) b35
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d17360 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 266 ∨ v 267 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr z))
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 (d8056 v h) (neg2 b265) b17

theorem d17361 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 266 ∨ v 267 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr z))
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d17365 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ v 267 ∨ v 20 ∨ ¬ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d17366 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ v 267 ∨ ¬ v 122 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d17368 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 110 ∨ v 111 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u2x2 h.g22.c3160 (neg2 b109) b77

theorem d17369 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 110 ∨ v 111 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u2x2 (d7936 v h) (neg2 b109) b7

theorem d17371 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 44 ∨ v 110 ∨ v 111 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u3x3 h.g22.c3165 (neg2 b109) (neg2 b85) b44

theorem d17372 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 52 ∨ v 110 ∨ v 111 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u3x3 h.g22.c3166 (neg2 b109) (neg2 b89) b52

theorem d17373 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 69 ∨ v 110 ∨ v 111 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u3x3 h.g22.c3162 (neg2 b109) (neg2 b69) b8

theorem d17375 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 73 ∨ v 110 ∨ v 111 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u3x3 h.g22.c3163 (neg2 b109) (neg2 b73) b20

theorem d17376 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 271 ∨ v 272 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  exact u2x2 (d8058 v h) (neg2 b269) b25

theorem d17377 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 271 ∨ v 272 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  exact u2x2 h.g45.c6496 (neg2 b269) b132

theorem d17379 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 27 ∨ v 271 ∨ v 272 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  exact u3x3 h.g45.c6499 (neg2 b269) (neg2 b127) b27

theorem d17380 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 30 ∨ v 271 ∨ v 272 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  exact u3x3 h.g45.c6501 (neg2 b269) (neg2 b140) b30

theorem d17381 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 29 ∨ v 271 ∨ v 272 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  exact u3x3 h.g45.c6500 (neg2 b269) (neg2 b136) b29

theorem d17382 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 148 ∨ v 271 ∨ v 272 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  exact u3x3 h.g45.c6503 (neg2 b269) (neg2 b148) b32

theorem d17383 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 122 ∨ v 271 ∨ v 272 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  exact u3x3 h.g45.c6498 (neg2 b269) (neg2 b122) b26

theorem d17385 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 2 ∨ ¬ v 230 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b274 : v 274 := u4x0 (d16914 v h) b275 b2 (neg2 b230)
  exact u2x2 (d12936 v h) b2 (neg2 b274)

theorem d17386 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 230 ∨ ¬ v 67 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b330 : v 330 := u5x3 (d17011 v h) b2 (neg2 b230) (neg2 b67) b331
  exact u2x2 (d12938 v h) b2 (neg2 b330)

theorem d17389 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 72 ∨ ¬ v 6 ∨ v 3 ∨ v 9 ∨ ¬ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : ¬ v 10 := u7x2 (d16405 v h) (neg2 b72) b9 b3 (neg2 b6) (neg2 b107) b33
  exact u3x3 (d16875 v h) (neg2 b72) b3 b10

theorem d17391 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 61 ∨ ¬ v 59 ∨ v 214 ∨ v 178 ∨ ¬ v 107 ∨ v 250 ∨ ¬ v 27 ∨ v 66 ∨ ¬ v 80 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b67 : v 67 := u5x3 h.g20.c2793 b57 b61 b66 b64
  have b63 : v 63 := u5x3 h.g20.c2799 b57 b61 b66 b64
  have b5 : v 5 := u3x2 h.g22.c3144 (neg2 b107) (neg2 b67)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b31 : ¬ v 31 := u4x1 h.g7.c605 (neg2 b27) (neg2 b59) (neg2 b63)
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d17392 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 148 ∨ v 256 ∨ v 182 ∨ v 218 ∨ v 219 ∨ v 183 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b184 : ¬ v 184 := u5x2 (d17212 v h) b16 (neg2 b69) b182 b183
  have b220 : ¬ v 220 := u5x2 (d17269 v h) b16 (neg2 b69) b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d17393 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 62 ∨ v 69 ∨ v 61 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 66 ∨ v 57 ∨ v 71 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u5x3 h.g20.c2798 b57 b61 b66 (neg2 b96)
  have b58 : v 58 := u5x0 h.g20.c2837 b69 b62 b71 (neg2 b96)
  exact u6x6 (d16692 v h) (neg2 b58) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)

theorem d17394 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 110 ∨ v 14 ∨ ¬ v 29 ∨ v 94 ∨ v 74 ∨ ¬ v 82 ∨ v 66 ∨ v 77 ∨ ¬ v 80 ∨ v 57 ∨ v 81 ∨ ¬ v 6 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b64 : v 64 := u11x0 (d17391 v h) b61 (neg2 b59) b214 b178 (neg2 b107) b250 (neg2 b27) b66 (neg2 b80) b57
  have b32 : ¬ v 32 := u4x1 h.g7.c606 (neg2 b27) (neg2 b59) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b8 : v 8 := u5x0 h.g12.c1263 b10 (neg2 b70) b14 b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b69 : ¬ v 69 := u8x0 (d17392 v h) b148 b256 b182 b218 b219 b183 b16
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b62 : ¬ v 62 := u4x3 h.g7.c604 (neg2 b27) (neg2 b30) (neg2 b59)
  have b96 : ¬ v 96 := u11x0 (d17393 v h) b62 b69 b61 (neg2 b2) (neg2 b34) b66 b57 b71 b153 b189
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b68 : v 68 := u5x4 h.g20.c2794 b57 b61 b66 (neg2 b95)
  have b111 : ¬ v 111 := u3x0 h.g22.c3183 (neg2 b95) b60
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b35 : v 35 := u5x0 h.g16.c1930 b73 b74 b39 b76
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b40 : ¬ v 40 := u4x1 h.g8.c690 (neg2 b35) (neg2 b59) (neg2 b64)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u5x5 h.g17.c2076 b36 b37 (neg2 b82) b39 b40

theorem d17395 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  exact u5x5 h.g36.c4664 b5 b35 b153 b189 b225

theorem d17396 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 110 ∨ v 14 ∨ ¬ v 29 ∨ v 94 ∨ v 74 ∨ ¬ v 82 ∨ v 66 ∨ v 77 ∨ ¬ v 80 ∨ v 57 ∨ v 81 ∨ ¬ v 6 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b59 : ¬ v 59 := u22x0 (d17394 v h) (neg2 b2) (neg2 b34) b110 b14 (neg2 b29) b94 b74 (neg2 b82) b66 b77 (neg2 b80) b57 b81 (neg2 b6) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b73
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b4 : ¬ v 4 := u6x0 (d17395 v h) (neg2 b2) (neg2 b34) (neg2 b6) b153 b189
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : ¬ v 199 := u5x2 (d9170 v h) b59 b58 b57 (neg2 b158)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d17397 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 6 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b80 : v 80 := u10x0 (d16808 v h) (neg2 b6) b76 b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b25 : ¬ v 25 := u13x0 (d16809 v h) b153 b189 (neg2 b80) (neg2 b6) b76 b57 b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b118
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : v 27 := u5x0 h.g14.c1683 b73 b74 (neg2 b79) b76
  have b14 : ¬ v 14 := u7x1 (d16780 v h) b74 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : ¬ v 2 := u21x0 (d17396 v h) b110 b14 (neg2 b29) b94 b74 (neg2 b82) b66 b77 (neg2 b80) b57 b81 (neg2 b6) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u4x2 (d17108 v h) b116 b115 (neg2 b86)
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d17398 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 84 ∨ v 59 ∨ ¬ v 57 ∨ v 35 ∨ ¬ v 33 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : v 38 := u5x2 h.g16.c1943 b35 b73 b75 (neg2 b84)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  exact u4x4 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57) (neg2 b62)

theorem d17403 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 153 ∨ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d17404 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 153 ∨ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d17405 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u11x0 (d17397 v h) (neg2 b6) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b8 : ¬ v 8 := u6x0 (d17403 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b14 : ¬ v 14 := u6x0 (d17404 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b16 : v 16 := u5x4 h.g11.c1209 b8 b77 (neg2 b70) b14
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17406 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 67 ∨ ¬ v 35 ∨ ¬ v 59 ∨ v 68 ∨ ¬ v 2 ∨ v 57 ∨ v 101 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b9 : ¬ v 9 := u4x1 h.g2.c178 (neg2 b2) (neg2 b58) (neg2 b61)
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d17407 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 95 ∨ v 230 ∨ v 4 ∨ ¬ v 35 ∨ v 8 ∨ ¬ v 59 ∨ v 193 ∨ v 157 ∨ v 112 ∨ v 156 ∨ v 192 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b111 : v 111 := u5x3 (d17373 v h) b8 (neg2 b69) b110 b112
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b60 : v 60 := u3x2 h.g22.c3183 (neg2 b111) (neg2 b95)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d17408 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 8 ∨ ¬ v 59 ∨ v 96 ∨ v 68 ∨ ¬ v 84 ∨ v 34 ∨ v 112 ∨ v 57 ∨ ¬ v 27 ∨ v 74 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 101 ∨ ¬ v 14 ∨ v 106 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b94 : ¬ v 94 := u10x0 (d17406 v h) b67 (neg2 b35) (neg2 b59) b68 (neg2 b2) b57 b101 b153 b189
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b69 : ¬ v 69 := u13x0 (d17407 v h) (neg2 b95) b230 b4 (neg2 b35) b8 (neg2 b59) b193 b157 b112 b156 b192 (neg2 b70)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b62 : ¬ v 62 := u4x3 h.g8.c688 (neg2 b35) (neg2 b38) (neg2 b59)
  have b61 : v 61 := u5x1 h.g20.c2809 b57 b62 b67 b68
  have b29 : ¬ v 29 := u4x1 h.g7.c603 (neg2 b27) (neg2 b59) (neg2 b61)
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b244 : ¬ v 244 := u4x1 (d17288 v h) b94 b243 b242
  have b10 : ¬ v 10 := u4x2 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b14)
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d17411 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 8 ∨ ¬ v 59 ∨ v 96 ∨ v 68 ∨ ¬ v 2 ∨ v 112 ∨ v 57 ∨ v 33 ∨ v 74 ∨ v 101 ∨ ¬ v 14 ∨ v 106 ∨ v 76 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  have b94 : ¬ v 94 := u10x0 (d17406 v h) b67 (neg2 b35) (neg2 b59) b68 (neg2 b2) b57 b101 b153 b189
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b39 : ¬ v 39 := u4x3 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b36)
  have b60 : ¬ v 60 := u4x3 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59)
  have b111 : ¬ v 111 := u3x0 h.g22.c3183 (neg2 b95) b60
  have b110 : v 110 := u4x1 (d17369 v h) b7 b111 b112
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b61 : v 61 := u5x1 h.g20.c2794 b57 b66 (neg2 b95) b68
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d17414 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 154 ∨ v 58 ∨ v 4 ∨ v 118 ∨ v 156 ∨ v 120 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3257 (neg2 b96) b58
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d17415 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 13 ∨ ¬ v 35 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 74 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x3 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d17416 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 2 ∨ ¬ v 59 ∨ ¬ v 34 ∨ v 74 ∨ v 76 ∨ v 153 ∨ v 189 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b50 : ¬ v 50 := u8x0 (d17415 v h) (neg2 b13) (neg2 b35) (neg2 b2) (neg2 b34) b74 b76 b73
  have b42 : v 42 := u5x2 h.g35.c4473 b18 b127 b50 b58
  have b43 : ¬ v 43 := u4x3 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d17421 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 74 ∨ ¬ v 14 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d17422 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 57 ∨ ¬ v 27 ∨ v 74 ∨ ¬ v 14 ∨ v 76 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : ¬ v 49 := u8x0 (d17421 v h) (neg2 b25) (neg2 b27) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b41 : v 41 := u4x0 (d8019 v h) b57 b49 b17
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d17423 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 59 ∨ v 96 ∨ v 68 ∨ ¬ v 84 ∨ v 34 ∨ v 112 ∨ v 57 ∨ v 33 ∨ ¬ v 27 ∨ v 74 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 101 ∨ ¬ v 14 ∨ v 106 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b8 : ¬ v 8 := u16x1 (d17411 v h) b5 (neg2 b59) b96 b68 (neg2 b2) b112 b57 b33 b74 b101 (neg2 b14) b106 b76 b153 b189
  exact u23x23 (d17408 v h) b5 b8 (neg2 b59) b96 b68 (neg2 b84) b34 b112 b57 (neg2 b27) b74 b156 b228 b192 b101 (neg2 b14) b106 b76 b71 b153 b189 (neg2 b70) (neg2 b79)

theorem d17424 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 8 ∨ v 240 ∨ v 31 ∨ v 63 ∨ v 132 ∨ ¬ v 13 ∨ v 26 ∨ ¬ v 2 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b55 : v 55 := u5x3 h.g43.c5999 b31 b132 b168 b63
  exact u4x4 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50) (neg2 b55)

theorem d17425 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 34 ∨ v 80 ∨ v 77 ∨ v 57 ∨ v 33 ∨ v 6 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b5 : v 5 := u23x0 (d17423 v h) (neg2 b59) b96 b68 (neg2 b84) b34 b112 b57 b33 (neg2 b27) b74 b156 b228 b192 b101 (neg2 b14) b106 b76 b71 b153 b189 (neg2 b70) (neg2 b79)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b230 : ¬ v 230 := u5x2 (d16901 v h) b94 b226 b228 b229
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  have b28 : ¬ v 28 := u4x1 h.g7.c602 (neg2 b27) (neg2 b59) (neg2 b60)
  have b13 : v 13 := u9x0 (d16727 v h) (neg2 b60) (neg2 b2) b80 (neg2 b59) (neg2 b27) b74 b101 b76
  have b19 : ¬ v 19 := u4x0 h.g5.c490 (neg2 b20) (neg2 b59) (neg2 b60)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b35 : ¬ v 35 := u4x0 h.g8.c686 (neg2 b36) (neg2 b59) (neg2 b60)
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b8 : ¬ v 8 := u4x0 h.g3.c273 (neg2 b14) (neg2 b36) (neg2 b39)
  have b261 : v 261 := u10x0 (d17424 v h) b8 b240 b31 b63 b132 (neg2 b13) b26 (neg2 b2) b34
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b194 : v 194 := u5x3 h.g37.c4754 b6 b35 (neg2 b163) b230
  have b339 : v 339 := u5x3 (d17020 v h) b252 b337 b338 (neg2 b75)
  exact u3x3 h.g51.c7077 (neg2 b339) (neg2 b194) b18

theorem d17426 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 240 ∨ v 203 ∨ v 202 ∨ v 201 ∨ v 78 ∨ v 26 ∨ ¬ v 58 ∨ ¬ v 63 ∨ ¬ v 2 ∨ v 34 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b204 : v 204 := u5x3 h.g36.c4591 b26 b34 (neg2 b158) b240
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b89 : v 89 := u5x0 (d17232 v h) b203 b201 (neg2 b204) b202
  have b55 : ¬ v 55 := u4x1 h.g9.c768 (neg2 b50) (neg2 b58) (neg2 b63)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  exact u5x5 h.g20.c2688 b52 (neg2 b89) b78 b55 b80

theorem d17427 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 203 ∨ v 36 ∨ v 202 ∨ v 201 ∨ v 26 ∨ v 4 ∨ v 308 ∨ ¬ v 58 ∨ v 235 ∨ v 238 ∨ ¬ v 63 ∨ v 239 ∨ ¬ v 2 ∨ v 34 ∨ v 80 ∨ v 93 ∨ v 6 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b158 : ¬ v 158 := u12x0 (d17426 v h) b240 b203 b202 b201 b78 b26 (neg2 b58) (neg2 b63) (neg2 b2) b34 b80
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b194 : v 194 := u5x3 h.g39.c4991 b8 b36 b158 b60
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b163 : v 163 := u5x2 h.g35.c4450 b18 b127 (neg2 b194) b235
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  exact u6x6 (d16965 v h) b6 (neg2 b163) b308 b305 b307 (neg2 b70)

theorem d17428 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 23 ∨ v 203 ∨ v 201 ∨ v 28 ∨ v 78 ∨ v 26 ∨ ¬ v 58 ∨ ¬ v 63 ∨ ¬ v 2 ∨ v 34 ∨ v 80 ∨ v 341 ∨ ¬ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b240 : v 240 := u12x1 (d17426 v h) (neg2 b158) b203 b202 b201 b78 b26 (neg2 b58) (neg2 b63) (neg2 b2) b34 b80
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b343 : v 343 := u6x5 (d17029 v h) (neg2 b240) b28 (neg2 b79) b341 b342
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  exact u2x2 h.g52.c7108 (neg2 b343) b216

theorem d17429 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 201 ∨ v 28 ∨ ¬ v 20 ∨ v 26 ∨ v 308 ∨ ¬ v 58 ∨ v 235 ∨ v 238 ∨ ¬ v 63 ∨ v 239 ∨ ¬ v 84 ∨ ¬ v 2 ∨ v 34 ∨ v 80 ∨ v 341 ∨ v 57 ∨ ¬ v 14 ∨ v 6 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b4 : ¬ v 4 := u4x0 h.g4.c348 (neg2 b14) (neg2 b58) (neg2 b63)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b8 : v 8 := u20x0 (d17427 v h) b203 b36 b202 b201 b26 b4 b308 (neg2 b58) b235 b238 (neg2 b63) b239 (neg2 b2) b34 b80 b93 b6 (neg2 b70) b18
  have b23 : ¬ v 23 := u4x3 h.g2.c217 (neg2 b8) (neg2 b14) (neg2 b20)
  have b158 : ¬ v 158 := u16x0 (d17428 v h) b23 b203 b201 b28 b78 b26 (neg2 b58) (neg2 b63) (neg2 b2) b34 b80 b341 (neg2 b79) b17 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b307 : v 307 := u6x4 (d16965 v h) b6 (neg2 b163) b308 b305 (neg2 b70)
  have b199 : ¬ v 199 := u3x1 h.g48.c6813 (neg2 b307) b6
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d17430 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 198 ∨ v 197 ∨ v 78 ∨ ¬ v 58 ∨ v 235 ∨ ¬ v 63 ∨ ¬ v 2 ∨ v 34 ∨ v 80 ∨ v 196 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b55 : ¬ v 55 := u4x1 h.g9.c768 (neg2 b50) (neg2 b58) (neg2 b63)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  exact u5x5 h.g20.c2688 b52 (neg2 b89) b78 b55 b80

theorem d17431 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 80 ∨ v 33 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d17405 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : ¬ v 25 := u8x0 (d17422 v h) b57 (neg2 b27) b74 (neg2 b14) b76 b17 (neg2 b3)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b59 : ¬ v 59 := u15x0 (d17425 v h) b34 b80 b77 b57 b33 b6 b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 b18
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b95 : ¬ v 95 := u5x3 h.g21.c2902 b59 b73 b74 b76
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b4 : ¬ v 4 := u4x0 h.g4.c348 (neg2 b14) (neg2 b58) (neg2 b63)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b201 : ¬ v 201 := u3x0 h.g29.c3771 (neg2 b94) b60
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b36 : v 36 := u24x0 (d17429 v h) b201 b28 (neg2 b20) b26 b308 (neg2 b58) b235 b238 (neg2 b63) b239 (neg2 b84) (neg2 b2) b34 b80 b341 b57 (neg2 b14) b6 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b23 : ¬ v 23 := u4x1 h.g5.c413 (neg2 b20) (neg2 b36) (neg2 b39)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b158 : ¬ v 158 := u12x0 (d17430 v h) b198 b197 b78 (neg2 b58) b235 (neg2 b63) (neg2 b2) b34 b80 b196 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b199 : ¬ v 199 := u5x3 h.g37.c4748 b6 b35 b158 b230
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d17432 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 59 ∨ ¬ v 34 ∨ v 80 ∨ v 77 ∨ v 93 ∨ v 118 ∨ ¬ v 27 ∨ v 156 ∨ v 120 ∨ v 101 ∨ ¬ v 14 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b4 : ¬ v 4 := u6x2 (d16665 v h) (neg2 b14) (neg2 b2) b153 b189 (neg2 b34)
  have b5 : v 5 := u10x0 (d17416 v h) (neg2 b2) (neg2 b59) (neg2 b34) b74 b76 b153 b189 b73 b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b60 : ¬ v 60 := u10x2 (d16734 v h) (neg2 b2) (neg2 b39) (neg2 b34) b80 (neg2 b59) (neg2 b27) b74 b101 b76
  have b95 : ¬ v 95 := u5x3 h.g21.c2983 b60 b77 b78 b80
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b154 : v 154 := u8x1 (d17414 v h) (neg2 b96) b58 b4 b118 b156 b120 (neg2 b70)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b62 : v 62 := u5x2 h.g20.c2837 b58 b69 b71 (neg2 b96)
  have b11 : ¬ v 11 := u4x1 h.g2.c184 (neg2 b5) (neg2 b59) (neg2 b62)
  have b38 : ¬ v 38 := u4x0 h.g8.c698 (neg2 b39) (neg2 b62) (neg2 b63)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17433 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 51 ∨ ¬ v 158 ∨ ¬ v 59 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  exact u5x5 h.g35.c4464 b18 b127 (neg2 b158) b50 b58

theorem d17434 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 158 ∨ ¬ v 59 ∨ ¬ v 34 ∨ v 80 ∨ v 77 ∨ ¬ v 27 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b132 : v 132 := u5x1 h.g36.c4545 b26 (neg2 b158) b50 b58
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  exact u4x4 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51) (neg2 b52)

theorem d17435 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 80 ∨ v 33 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b34 : v 34 := u12x0 (d17431 v h) b80 b33 b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d17405 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : ¬ v 25 := u8x0 (d17422 v h) b57 (neg2 b27) b74 (neg2 b14) b76 b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b2 : ¬ v 2 := u19x0 (d17432 v h) (neg2 b59) (neg2 b34) b80 b77 b93 b118 (neg2 b27) b156 b120 b101 (neg2 b14) b76 b71 b153 b189 (neg2 b70) b73 b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b51 : v 51 := u5x0 h.g19.c2580 b73 b74 b55 b76
  have b5 : v 5 := u8x0 (d17433 v h) (neg2 b51) (neg2 b158) (neg2 b59) (neg2 b34) b153 b189 b18
  have b35 : ¬ v 35 := u11x0 (d17434 v h) (neg2 b5) (neg2 b51) b55 (neg2 b158) (neg2 b59) (neg2 b34) b80 b77 (neg2 b27) b101
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b21 : v 21 := u5x1 (d16877 v h) b74 b68 b66 b17
  have b52 : v 52 := u5x0 h.g20.c2679 b77 b54 b55 b80
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g1.c154 (neg2 b5) (neg2 b51) (neg2 b52)
  have b20 : ¬ v 20 := u7x5 (d9533 v h) b225 b9 (neg2 b21) b189 b153 b7
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  exact u5x5 h.g13.c1439 b20 b77 b78 (neg2 b75) b80

theorem d17436 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 5 ∨ ¬ v 63 ∨ ¬ v 34 ∨ v 74 ∨ v 76 ∨ v 153 ∨ v 189 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b50 : ¬ v 50 := u8x0 (d17415 v h) (neg2 b13) (neg2 b35) (neg2 b2) (neg2 b34) b74 b76 b73
  have b42 : v 42 := u5x2 h.g35.c4473 b18 b127 b50 b58
  have b43 : ¬ v 43 := u4x3 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d17437 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 63 ∨ ¬ v 34 ∨ v 57 ∨ v 74 ∨ ¬ v 14 ∨ v 6 ∨ v 76 ∨ v 153 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b2 : ¬ v 2 := u10x0 (d17436 v h) b5 (neg2 b63) (neg2 b34) b74 b76 b153 b189 b73 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b51 : v 51 := u5x0 h.g19.c2580 b73 b74 b55 b76
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  exact u5x5 h.g35.c4453 b18 b127 b163 b50 b235

theorem d17438 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ v 95 ∨ ¬ v 63 ∨ v 59 ∨ ¬ v 34 ∨ v 57 ∨ v 81 ∨ v 120 ∨ ¬ v 107 ∨ v 101 ∨ ¬ v 14 ∨ v 124 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b4 : ¬ v 4 := u6x2 (d16665 v h) (neg2 b14) (neg2 b2) b153 b189 (neg2 b34)
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b126 : ¬ v 126 := u3x0 h.g24.c3290 (neg2 b96) b59
  have b121 : ¬ v 121 := u3x0 h.g23.c3257 (neg2 b96) b58
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : ¬ v 199 := u5x2 (d9170 v h) b59 b58 b57 (neg2 b158)
  exact u5x5 h.g35.c4458 b18 b127 (neg2 b158) b199 b58

theorem d17439 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d17405 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b25 : ¬ v 25 := u8x0 (d17422 v h) b57 (neg2 b27) b74 (neg2 b14) b76 b17 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b34 : v 34 := u12x0 (d17431 v h) b80 b33 b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b59 : ¬ v 59 := u12x0 (d17435 v h) b80 b33 b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b95 : ¬ v 95 := u5x3 h.g21.c2902 b59 b73 b74 b76
  have b5 : v 5 := u13x0 (d17437 v h) (neg2 b63) (neg2 b34) b57 b74 (neg2 b14) b6 b76 b153 b189 b17 (neg2 b3) b18
  have b2 : ¬ v 2 := u17x0 (d17438 v h) (neg2 b5) b95 (neg2 b63) b59 (neg2 b34) b57 b81 b120 (neg2 b107) b101 (neg2 b14) b124 b153 b189 (neg2 b70) b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b51 : v 51 := u5x0 h.g19.c2580 b73 b74 b55 b76
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  have b4 : ¬ v 4 := u4x0 h.g4.c348 (neg2 b14) (neg2 b58) (neg2 b63)
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d17440 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 59 ∨ ¬ v 29 ∨ ¬ v 82 ∨ v 66 ∨ v 57 ∨ v 33 ∨ ¬ v 27 ∨ v 106 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1827 b33 b37 (neg2 b82) b67
  exact u4x4 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59) (neg2 b64)

theorem d17441 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 29 ∨ ¬ v 80 ∨ v 118 ∨ ¬ v 27 ∨ v 74 ∨ ¬ v 14 ∨ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b69 : ¬ v 69 := u7x1 (d16747 v h) b4 b26 (neg2 b80) (neg2 b79) (neg2 b70) b118
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17442 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d17405 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b57 : ¬ v 57 := u8x0 (d16752 v h) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b25 : ¬ v 25 := u8x0 (d17422 v h) b57 (neg2 b27) b74 (neg2 b14) b76 b17 (neg2 b3)
  have b80 : v 80 := u11x0 (d17439 v h) b33 b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b5 : ¬ v 5 := u14x0 (d17441 v h) (neg2 b34) (neg2 b29) (neg2 b80) b118 (neg2 b27) b74 (neg2 b14) b76 b153 b189 (neg2 b70) (neg2 b79) b73
  have b63 : ¬ v 63 := u13x1 (d17437 v h) b5 (neg2 b34) b57 b74 (neg2 b14) b6 b76 b153 b189 b17 (neg2 b3) b18
  have b59 : ¬ v 59 := u11x1 (d17440 v h) b5 (neg2 b29) (neg2 b82) b66 b57 b33 (neg2 b27) b106 b153 b189
  exact u5x5 h.g21.c2905 b59 b73 b74 b63 b76

theorem d17443 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 96 ∨ v 68 ∨ ¬ v 84 ∨ v 34 ∨ ¬ v 59 ∨ v 80 ∨ v 57 ∨ ¬ v 35 ∨ v 25 ∨ ¬ v 33 ∨ ¬ v 27 ∨ v 74 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 101 ∨ ¬ v 14 ∨ v 106 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b8 : v 8 := u23x1 (d17408 v h) b5 (neg2 b59) b96 b68 (neg2 b84) b34 b112 b57 (neg2 b27) b74 b156 b228 b192 b101 (neg2 b14) b106 b76 b71 b153 b189 (neg2 b70) (neg2 b79)
  have b38 : ¬ v 38 := u9x0 (d16774 v h) (neg2 b35) b67 b68 (neg2 b59) (neg2 b27) b25 b57 (neg2 b79)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  exact u5x5 h.g17.c2029 b36 b77 b38 b39 b80

theorem d17444 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 59 ∨ v 80 ∨ v 57 ∨ ¬ v 35 ∨ v 25 ∨ ¬ v 33 ∨ ¬ v 27 ∨ v 74 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 115 ∨ v 101 ∨ ¬ v 14 ∨ v 106 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b5 : v 5 := u26x0 (d17443 v h) b96 b68 (neg2 b84) b34 (neg2 b59) b80 b57 (neg2 b35) b25 (neg2 b33) (neg2 b27) b74 b156 b228 b192 b101 (neg2 b14) b106 b76 b71 b153 b189 (neg2 b70) (neg2 b79) (neg2 b3)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b60 : v 60 := u9x3 (d16772 v h) (neg2 b5) (neg2 b13) b101 (neg2 b59) (neg2 b27) b77 (neg2 b2) b80
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d17445 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 80 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d17405 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b33 : v 33 := u10x0 (d17442 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b35 : v 35 := u7x2 (d14814 v h) b76 b6 (neg2 b3) b74 (neg2 b33) b73
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b34 : v 34 := u23x0 (d17444 v h) (neg2 b59) b80 b57 (neg2 b35) b25 (neg2 b33) (neg2 b27) b74 b156 b228 b192 b115 b101 (neg2 b14) b106 b76 b71 b153 b189 (neg2 b70) (neg2 b79) (neg2 b3)
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b60 : ¬ v 60 := u11x1 (d16733 v h) b39 (neg2 b34) b80 (neg2 b59) (neg2 b27) b74 b101 b76 b77 b73
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  have b5 : v 5 := u13x0 (d17437 v h) (neg2 b63) (neg2 b34) b57 b74 (neg2 b14) b6 b76 b153 b189 b17 (neg2 b3) b18
  exact u4x4 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59) (neg2 b63)

theorem d17446 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 95 ∨ ¬ v 63 ∨ ¬ v 13 ∨ v 57 ∨ v 115 ∨ v 101 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b58 : ¬ v 58 := u4x2 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b63)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d17447 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d17405 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b33 : v 33 := u10x0 (d17442 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b35 : v 35 := u7x2 (d14814 v h) b76 b6 (neg2 b3) b74 (neg2 b33) b73
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b59 : ¬ v 59 := u11x0 (d17445 v h) b80 b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b95 : ¬ v 95 := u5x3 h.g21.c2902 b59 b73 b74 b76
  have b34 : v 34 := u9x0 (d17446 v h) b95 (neg2 b63) (neg2 b13) b57 b115 b101 b153 b189
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b5 : v 5 := u13x0 (d17437 v h) (neg2 b63) (neg2 b34) b57 b74 (neg2 b14) b6 b76 b153 b189 b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b69 : v 69 := u7x6 (d12376 v h) b71 b2 b72 b26 (neg2 b27) (neg2 b5)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b49 : v 49 := u4x2 (d8028 v h) b25 b168 b57
  have b204 : v 204 := u4x1 (d8022 v h) b168 b25 b57
  have b203 : v 203 := u6x2 (d17237 v h) b8 (neg2 b69) b201 (neg2 b204) b202
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  exact u3x3 h.g26.c3488 (neg2 b157) (neg2 b92) b50

theorem d17448 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 71 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u10x0 (d17405 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b33 : v 33 := u10x0 (d17442 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b35 : v 35 := u7x2 (d14814 v h) b76 b6 (neg2 b3) b74 (neg2 b33) b73
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b80 : v 80 := u10x0 (d17447 v h) b76 b71 b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b63 : ¬ v 63 := u13x1 (d17437 v h) b5 (neg2 b34) b57 b74 (neg2 b14) b6 b76 b153 b189 b17 (neg2 b3) b18
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b2 : ¬ v 2 := u10x1 (d17416 v h) b5 (neg2 b59) (neg2 b34) b74 b76 b153 b189 b73 b18
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  exact u7x7 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154

theorem d17449 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 8 ∨ ¬ v 59 ∨ v 80 ∨ v 78 ∨ ¬ v 6 ∨ ¬ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b63 : ¬ v 63 := u4x3 h.g8.c689 (neg2 b35) (neg2 b39) (neg2 b59)
  have b37 : v 37 := u5x1 h.g17.c2062 b36 b78 (neg2 b83) b80
  have b61 : v 61 := u5x1 h.g21.c3040 b60 b78 b63 b80
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d17450 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 194 ∨ ¬ v 26 ∨ v 158 ∨ ¬ v 59 ∨ v 80 ∨ v 230 ∨ v 27 ∨ v 78 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 83 ∨ ¬ v 2 ∨ ¬ v 69 ∨ v 57 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b8 : v 8 := u5x0 h.g11.c1234 (neg2 b69) (neg2 b70) b14 b80
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b35 : ¬ v 35 := u8x0 (d17449 v h) (neg2 b39) (neg2 b8) (neg2 b59) b80 b78 (neg2 b6) (neg2 b83)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b42 : v 42 := u5x2 h.g35.c4494 b18 (neg2 b122) b199 b58
  exact u4x4 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d17451 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 35 ∨ v 194 ∨ v 158 ∨ ¬ v 59 ∨ v 230 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d17452 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 194 ∨ v 158 ∨ ¬ v 59 ∨ v 230 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 21 ∨ ¬ v 74 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u4x0 (d16322 v h) b116 b5 b17
  have b198 : ¬ v 198 := u7x0 (d13128 v h) (neg2 b21) b67 (neg2 b6) b5 (neg2 b76) b66
  have b61 : ¬ v 61 := u7x0 (d17451 v h) (neg2 b35) b194 b158 (neg2 b59) b230 (neg2 b6)
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b40 : ¬ v 40 := u4x1 h.g8.c690 (neg2 b35) (neg2 b59) (neg2 b64)
  have b19 : v 19 := u7x5 (d15602 v h) (neg2 b79) b198 b234 b162 b27 b5
  exact u10x10 (d16443 v h) b40 b57 b66 (neg2 b19) (neg2 b94) (neg2 b35) b17 b33 (neg2 b74) (neg2 b59)

theorem d17453 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 59 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 21 ∨ ¬ v 74 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b78 : ¬ v 78 := u5x1 (d16648 v h) (neg2 b106) (neg2 b25) (neg2 b70) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b26 : v 26 := u3x2 h.g23.c3246 (neg2 b120) (neg2 b79)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b14 : v 14 := u20x0 (d17450 v h) b194 (neg2 b26) b158 (neg2 b59) b80 b230 b27 b78 (neg2 b6) (neg2 b25) (neg2 b83) (neg2 b2) (neg2 b69) b57 b153 b189 (neg2 b70) b17 b18
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b5 : v 5 := u16x0 (d17452 v h) b194 b158 (neg2 b59) b230 b27 (neg2 b6) (neg2 b21) (neg2 b74) b57 b33 (neg2 b76) b153 b189 (neg2 b79) b17
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b61 : v 61 := u5x1 h.g21.c3040 b60 b78 b63 b80
  have b77 : v 77 := u5x1 h.g21.c2986 b60 b78 b63 b80
  have b19 : ¬ v 19 := u4x0 h.g5.c491 (neg2 b21) (neg2 b59) (neg2 b61)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u6x6 (d17172 v h) (neg2 b77) b27 (neg2 b163) b161 b162 b160

theorem d17454 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 198 ∨ v 5 ∨ v 27 ∨ ¬ v 76 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  exact u7x7 (d15602 v h) (neg2 b79) b198 b234 b162 b27 b19 b5

theorem d17455 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 59 ∨ v 27 ∨ ¬ v 6 ∨ v 67 ∨ ¬ v 21 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u4x0 (d16322 v h) b116 b5 b17
  have b198 : ¬ v 198 := u7x0 (d13128 v h) (neg2 b21) b67 (neg2 b6) b5 (neg2 b76) b66
  have b19 : v 19 := u6x0 (d17454 v h) b198 b5 b27 (neg2 b76) (neg2 b79)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  exact u4x4 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59) (neg2 b64)

theorem d17456 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 124 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 80 ∨ v 125 ∨ v 161 ∨ v 197 ∨ v 27 ∨ v 78 ∨ ¬ v 6 ∨ ¬ v 21 ∨ ¬ v 74 ∨ v 81 ∨ ¬ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b61 : v 61 := u5x1 h.g21.c3040 b60 b78 b63 b80
  have b77 : v 77 := u5x1 h.g21.c2986 b60 b78 b63 b80
  have b19 : ¬ v 19 := u4x0 h.g5.c491 (neg2 b21) (neg2 b59) (neg2 b61)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  exact u5x5 h.g35.c4449 b18 b127 b163 b199 b58

theorem d17457 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 21 ∨ ¬ v 74 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b78 : ¬ v 78 := u5x1 (d16648 v h) (neg2 b106) (neg2 b25) (neg2 b70) (neg2 b3)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b34 : v 34 := u16x0 (d17453 v h) (neg2 b59) b80 (neg2 b69) (neg2 b21) (neg2 b74) b57 b33 (neg2 b76) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b5 : v 5 := u13x0 (d17455 v h) (neg2 b59) b27 (neg2 b6) b67 (neg2 b21) b57 b33 (neg2 b76) b153 b189 (neg2 b79) b17
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b8 : ¬ v 8 := u16x0 (d17456 v h) b124 (neg2 b5) (neg2 b59) b80 b125 b161 b197 b27 b78 (neg2 b6) (neg2 b21) (neg2 b74) b81 (neg2 b76) b18
  have b111 : v 111 := u5x3 (d17373 v h) b8 (neg2 b69) b110 b112
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d17458 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 62 ∨ v 198 ∨ ¬ v 96 ∨ v 27 ∨ ¬ v 6 ∨ v 67 ∨ v 75 ∨ ¬ v 21 ∨ v 57 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u4x0 (d16322 v h) b116 b5 b17
  have b19 : v 19 := u6x0 (d17454 v h) b198 b5 b27 (neg2 b76) (neg2 b79)
  have b61 : v 61 := u5x1 h.g20.c2792 b57 b66 b67 (neg2 b96)
  have b68 : v 68 := u7x1 (d13130 v h) (neg2 b19) (neg2 b21) b67 (neg2 b6) b5 b66
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61) (neg2 b62)

theorem d17459 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 59 ∨ v 80 ∨ v 161 ∨ v 27 ∨ v 78 ∨ ¬ v 6 ∨ v 95 ∨ ¬ v 83 ∨ ¬ v 74 ∨ v 57 ∨ v 157 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b77 : v 77 := u6x1 (d12346 v h) b80 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b160 : v 160 := u6x5 (d17172 v h) (neg2 b77) b27 (neg2 b163) b161 b162
  have b384 : v 384 := u5x2 (d14069 v h) b57 b95 b383 b94
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b199 : ¬ v 199 := u3x1 h.g56.c7451 (neg2 b384) b59
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d17460 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 35 ∨ v 162 ∨ v 59 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 74 ∨ v 118 ∨ v 57 ∨ v 121 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b26 : v 26 := u3x2 h.g23.c3246 (neg2 b120) (neg2 b79)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b199 : ¬ v 199 := u5x3 h.g38.c4840 b27 b35 (neg2 b163) b59
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d17461 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 69 ∨ ¬ v 21 ∨ ¬ v 74 ∨ v 57 ∨ v 33 ∨ ¬ v 76 ∨ v 153 ∨ v 189 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b78 : ¬ v 78 := u5x1 (d16648 v h) (neg2 b106) (neg2 b25) (neg2 b70) (neg2 b3)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b59 : ¬ v 59 := u15x0 (d17457 v h) b80 (neg2 b69) (neg2 b21) (neg2 b74) b57 b33 (neg2 b76) b153 b189 (neg2 b70) (neg2 b79) b17 (neg2 b3) b18
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b62 : v 62 := u5x2 h.g21.c2918 b59 b73 b75 (neg2 b96)
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b5 : v 5 := u15x0 (d17458 v h) (neg2 b62) b198 (neg2 b96) b27 (neg2 b6) b67 b75 (neg2 b21) b57 (neg2 b76) b153 b189 (neg2 b79) b17
  have b35 : ¬ v 35 := u16x0 (d17459 v h) (neg2 b5) b59 b80 b161 b27 b78 (neg2 b6) b95 (neg2 b83) (neg2 b74) b57 b157 b17 (neg2 b3) b18
  have b261 : ¬ v 261 := u14x0 (d17460 v h) b35 b162 b59 (neg2 b6) (neg2 b25) (neg2 b74) b118 b57 b121 (neg2 b79) b17 (neg2 b3) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b58 : ¬ v 58 := u6x0 (d16682 v h) (neg2 b34) b189 b153 (neg2 b2) (neg2 b62)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d17462 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 194 ∨ v 158 ∨ ¬ v 38 ∨ v 58 ∨ ¬ v 59 ∨ v 230 ∨ ¬ v 6 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g8.c688 (neg2 b35) (neg2 b38) (neg2 b59)
  have b61 : ¬ v 61 := u7x0 (d17451 v h) (neg2 b35) b194 b158 (neg2 b59) b230 (neg2 b6)
  have b64 : v 64 := u5x4 h.g21.c2892 b58 b61 b62 b71
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g8.c690 (neg2 b35) (neg2 b59) (neg2 b64)
  exact u5x5 h.g44.c6208 b16 b40 b158 b194 b230

theorem d17463 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 144 ∨ v 194 ∨ v 158 ∨ ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 80 ∨ v 230 ∨ ¬ v 69 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b31 : ¬ v 31 := u4x1 h.g6.c530 (neg2 b30) (neg2 b38) (neg2 b39)
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b180 : ¬ v 180 := u5x2 (d17204 v h) (neg2 b69) b14 b178 b179
  have b252 : ¬ v 252 := u5x2 (d17307 v h) (neg2 b69) b14 b251 b250
  have b216 : ¬ v 216 := u5x2 (d17260 v h) (neg2 b69) b14 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

end Cached8101.EightSquare
